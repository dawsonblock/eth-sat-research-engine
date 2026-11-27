import ModeCount.HistogramIteratorCost
import ModeCount.NativeLeafCost

namespace ModeCount.Packet.Iterator
open NativeLeafCost

abbrev DigitTable := ℕ → ℕ → (ℕ → ℤ)

/-- Follow the product accumulator from the first row to the last, charging
the native register ledger on the value actually returned by the preceding
multiplication. Table lookup and construction are outside this ledger. -/
def rowProductCharge (p e taps : ℕ) (tap : ℕ → ℕ) (table : DigitTable)
    (row : ℕ) (acc : ℕ → ℤ) : Word → ℕ
  | [] => 0
  | tag :: w =>
    let val := table row tag
    scalarCharge p e taps tap acc val +
      rowProductCharge p e taps tap table (row+1) (NativeProduct.native p e taps tap acc val) w

private theorem row_product_bound (p e taps : ℕ) (ht : taps ≤ e) (tap : ℕ → ℕ)
    (table : DigitTable) (row : ℕ) (acc : ℕ → ℤ) (w : Word) :
    rowProductCharge p e taps tap table row acc w ≤ w.length*scalarBound p e := by
  induction w generalizing row acc with
  | nil => simp [rowProductCharge]
  | cons tag w ih =>
    rw [rowProductCharge,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (scalar_bound _ _ _ ht _ _ _) (ih _ _)).trans_eq (Nat.add_comm ..)

/-- The tuple sum starts each row product at the multiplicative unit and
adds the result to the running coefficient once per emission. -/
def productLoopCharge (p e taps : ℕ) (tap : ℕ → ℕ) (table : DigitTable) (ws : List Word) :=
  (ws.map fun w => rowProductCharge p e taps tap table 0 (fun i => if i=0 then 1 else 0) w
    + addCharge p e).sum

theorem native_packet_bound {rows : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) (p e taps : ℕ) (ht : taps ≤ e)
    (tap : ℕ → ℕ) (table : DigitTable) :
    productLoopCharge p e taps tap table ws ≤ ws.length * (rows*scalarBound p e+addCharge p e) := by
  have lengths := emitted_length run
  clear run
  induction ws with
  | nil => simp [productLoopCharge]
  | cons w ws ih =>
    have one := row_product_bound p e taps ht tap table 0 (fun i => if i=0 then 1 else 0) w
    rw [lengths _ List.mem_cons_self] at one
    have tail := ih (fun v hv => lengths v (List.mem_cons_of_mem _ hv))
    rw [List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (Nat.add_le_add_right one _) tail).trans_eq (Nat.add_comm ..)

theorem scheduled_native_packet {rows lam d s : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) (hl : 64 ≤ lam)
    (low : 2^(lam-1) ≤ s) (high : s ≤ 2^lam) (width : rows ≤ 2^aSched lam d)
    (p e taps : ℕ) (ht : taps ≤ e) (tap : ℕ → ℕ) (table : DigitTable) :
    (productLoopCharge p e taps tap table ws : ℝ) ≤
      Real.exp ((s:ℝ)/Real.sqrt lam) * ((rows*scalarBound p e+addCharge p e : ℕ):ℝ) := by
  exact (show (productLoopCharge p e taps tap table ws : ℝ) ≤
    (ws.length:ℝ)*((rows*scalarBound p e+addCharge p e : ℕ):ℝ) by
      exact_mod_cast native_packet_bound run p e taps ht tap table).trans
    (mul_le_mul_of_nonneg_right (scheduled_visit_count run hl low high width) (by positivity))

/-- Each feasible positive targeted exponent consumes a row. The allocated
affine table has one scalar for the constant and one per targeted exponent
in each row. Each scalar has e coefficient registers of p payload bits. -/
theorem affine_table_payload (r e p : ℕ) (powers : List ℕ)
    (positive : ∀ k ∈ powers, 0 < k) (fits : powers.sum ≤ r) :
    e*r*(powers.length+1)*p ≤ e*r*(r+1)*p := by
  have cost (ps : List ℕ) (h : ∀ k ∈ ps, 0 < k) : ps.length ≤ ps.sum := by
    induction ps with
    | nil => simp
    | cons k ps ih =>
      have hk := h k List.mem_cons_self
      have tail := ih (fun j hj => h j (List.mem_cons_of_mem k hj))
      simp only [List.length_cons,List.sum_cons]
      omega
  exact Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ (Nat.add_le_add_right ((cost _ positive).trans fits) 1))

end ModeCount.Packet.Iterator
