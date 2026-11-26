import ModeCount.BinaryPolynomial

namespace ModeCount.FieldKernelCost
open BinaryPolynomial

/-- A register-machine ledger for a scan of a binary word. One slot stores
one payload bit. Twelve slots per bit reserve inputs, outputs, temporary
shift/XOR words, and counters. Each iteration releases its temporaries. -/
structure Cost where
  scans : ℕ
  bitCharge : ℕ
  peakSlots : ℕ

def tick (width : ℕ) (tail : Cost) : Cost :=
  let charge := 12*(width+1)
  ⟨tail.scans+1,charge+tail.bitCharge,max charge tail.peakSlots⟩

def stop (width : ℕ) : Cost := tick width ⟨0,0,0⟩

def bounded (v : Cost) (steps width : ℕ) :=
  v.scans ≤ steps ∧ v.bitCharge ≤ steps*(12*(width+1)) ∧ v.peakSlots ≤ 12*(width+1)

private theorem one (w W : ℕ) (le : w ≤ W) : bounded (stop w) 1 W := by
  simp [bounded,stop,tick]; omega

private theorem more (v : Cost) (k w W : ℕ) (h : bounded v k W) (le : w ≤ W) :
    bounded (tick w v) (k+1) W := by
  obtain ⟨hs,hw,hp⟩ := h
  simp only [bounded,tick,max_le_iff,Nat.add_mul,Nat.one_mul]
  omega

private theorem finish (w W k : ℕ) (le : w ≤ W) : bounded (stop w) (k+1) W := by
  have h := one w W le
  unfold bounded at *
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- Follows the same guard, updated word and fuel as remSteps. -/
def remCost (f : ℕ) : ℕ → ℕ → Cost
  | 0, a => stop (max a.size f.size)
  | k+1, a => if a ≠ 0 ∧ f.size ≤ a.size then
      tick (max a.size f.size) (remCost f k (cancel a f))
    else stop (max a.size f.size)

theorem remainder_cost (f k a W : ℕ) (hf : f ≠ 0) (ha : a.size ≤ W) (hw : f.size ≤ W) :
    bounded (remCost f k a) (k+1) W := by
  induction k generalizing a with
  | zero => exact one _ _ (max_le ha hw)
  | succ k ih =>
    rw [remCost]
    split
    · rename_i h
      exact more _ _ _ _ (ih _ ((cancel_size h.1 hf h.2).le.trans ha)) (max_le ha hw)
    · exact finish _ _ _ (max_le ha hw)

private theorem xor_size (a b W : ℕ) (ha : a.size ≤ W) (hb : b.size ≤ W) :
    (a ^^^ b).size ≤ W :=
  Nat.size_le.mpr (Nat.xor_lt_two_pow (Nat.size_le.mp ha) (Nat.size_le.mp hb))

/-- Product register widths are updated before the next iteration, just as in
the mutable loop. The separate modular reduction is charged by remCost. -/
def productCost : ℕ → ℕ → ℕ → ℕ → Cost
  | 0, a,b,z => stop (max (max a.size b.size) z.size)
  | k+1,a,b,z =>
    let width := max (max (a <<< 1).size b.size) z.size
    if b=0 then stop (max (max a.size b.size) z.size) else
      tick width (productCost k (a <<< 1) (b >>> 1) (if b.testBit 0 then z ^^^ a else z))

theorem product_cost (k a b z W : ℕ) (h : a.size+b.size ≤ W) (hz : z.size ≤ W) :
    bounded (productCost k a b z) (k+1) W ∧ (productSteps k a b z).size ≤ W := by
  have input : max (max a.size b.size) z.size ≤ W := max_le (max_le (by omega) (by omega)) hz
  induction k generalizing a b z with
  | zero => exact ⟨one _ _ input,hz⟩
  | succ k ih =>
    by_cases zero : b=0
    · simp [productCost,productSteps,zero] at *
      exact ⟨finish _ _ _ (by omega),hz⟩
    · have smaller := shr_size zero
      have shift : (a <<< 1).size ≤ a.size+1 := by
        by_cases az : a=0
        · simp [az]
        · rw [Nat.size_shiftLeft az]
      have nh : (a <<< 1).size+(b >>> 1).size ≤ W := by omega
      have nz : (if b.testBit 0 then z ^^^ a else z).size ≤ W := by
        split
        · exact xor_size z a W hz (by omega)
        · exact hz
      have next :=  ih _ _ _ nh nz (max_le (max_le (by omega) (by omega)) nz)
      simp only [productCost,productSteps,if_neg zero]
      exact ⟨more _ _ _ _ next.1 (max_le (max_le (by omega) (by omega)) hz),next.2⟩

/-- One modular square or product, including reduction and the live modulus.
Nonzero inputs need no special guarding. The bound also covers zero operands. -/
theorem mulMod_cost (a b f d : ℕ) (hf : f ≠ 0) (ha : a.size ≤ d) (hb : b.size ≤ d)
    (hw : f.size ≤ d+1) :
    let z := productSteps b.size a b 0
    let rows := productCost b.size a b 0
    let red := remCost f z.size z
    rows.bitCharge+red.bitCharge ≤ (3*d+3)*(12*(2*d+2)) ∧
      f.size+max rows.peakSlots red.peakSlots ≤ d+1+12*(2*d+2) := by
  dsimp only
  obtain ⟨prod,width⟩ := product_cost b.size a b 0 (2*d+1) (by omega) (by simp)
  have red := remainder_cost f (productSteps b.size a b 0).size _ (2*d+1) hf width (by omega)
  obtain ⟨_,pwork,pspace⟩ := prod
  obtain ⟨_,rwork,rspace⟩ := red
  constructor
  · calc
      _ ≤ (b.size+1+(productSteps b.size a b 0).size+1)*(12*(2*d+2)) := by
        rw [show b.size+1+(productSteps b.size a b 0).size+1 =
          (b.size+1)+((productSteps b.size a b 0).size+1) by omega,Nat.add_mul]
        exact Nat.add_le_add pwork rwork
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · exact Nat.add_le_add hw (max_le pspace rspace)

end ModeCount.FieldKernelCost
