import ModeCount.ResultLoopExpressions
import ModeCount.PathStorage
import ModeCount.Subexponential
import ModeCount.PrescribedSchedule
import ModeCount.NativeLeaf
import ModeCount.NativeScratch

namespace ModeCount.NativeLeafCost
open NativeProduct NativeJet Finset Packet
open scoped Classical

/-- Signed register width for the fixed 64-bit path and the masked wide path. -/
def width (p e : ℕ) := max 65 (2*(p+Nat.clog 2 e)+3)

/-- A multiply-accumulate is charged four schoolbook width squares. Fixed scans
cover input masking, slot initialization, row and reduction guards, and output masking.
This ledger starts at integer registers and ends before Python tuple conversion. -/
def scalarCharge (p e count : ℕ) (tap : ℕ → ℕ) (a b : ℕ → ℤ) : ℕ :=
  let visits := fun {S : Type} [CommRing S] [DecidableEq S] (mask : S → S) (l r : ℕ → S) =>
    multiplyAdds e (mask ∘ l) + tapVisits mask count tap e (e-1) (convolve e (mask ∘ l) (mask ∘ r))
  let operations := if p ≤ 64 then visits (wordMask p) (fun i => (a i : Word)) (fun i => (b i : Word))
    else visits (wideMask p) a b
  (operations+8*(e+1)) * (4*(width p e)^2)

def scalarBound (p e : ℕ) := (2*e^2+8*(e+1)) * (4*(width p e)^2)

theorem scalar_bound (p e count : ℕ) (hc : count ≤ e) (tap : ℕ → ℕ) (a b : ℕ → ℤ) :
    scalarCharge p e count tap a b ≤ scalarBound p e := by
  have lim : e*e+(e-1)*count ≤ 2*e^2 := by
    have := Nat.mul_le_mul (Nat.sub_le e 1) hc
    nlinarith
  unfold scalarCharge scalarBound
  dsimp only
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  split
  · exact (loop_counts ..).trans lim
  · exact (loop_counts ..).trans lim

/-- All output-slot values at every completed reduction stage fit the charged wide width. -/
theorem scratch_width (p e n count : ℕ) (hn : n≤e) (hc : count≤e) (tap : ℕ → ℕ)
    (a b : ℕ → ℤ) (i : ℕ) :
    |trim (wideMask p) count tap e n (convolve e (wideMask p ∘ a) (wideMask p ∘ b)) i|
      < (2:ℤ)^(width p e - 1) := by
  apply (scratch_bits p e n count hn hc tap a b i).trans_le
  apply pow_le_pow_right₀ (by norm_num)
  unfold width
  omega

def addCharge (p e : ℕ) := 4*e*width p e

def jetCharge (p e count ell : ℕ) (tap : ℕ → ℕ) (a b : Array2) :=
  ∑ i ∈ range ell, ∑ j ∈ range (ResultLoop.columns ell i ell), (scalarCharge p e count tap (a i) (b j) + addCharge p e)

def jetBound (p e ell : ℕ) := (ell*(ell+1)/2)*(scalarBound p e+addCharge p e)

private theorem triangle (ell : ℕ) : (∑ i ∈ range ell, (ell-i))=ell*(ell+1)/2 := by
  have twice (n : ℕ) : 2*(∑ i ∈ range n, (n-i))=n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero]
      rw [Nat.mul_add,ih]
      ring
  have := twice ell
  omega

theorem jet_bound (p e count ell : ℕ) (hc : count ≤ e) (tap : ℕ → ℕ) (a b : Array2) :
    jetCharge p e count ell tap a b ≤ jetBound p e ell := by
  simp only [jetCharge,ResultLoop.columns,Nat.min_eq_left (Nat.sub_le ..)]
  calc
    _ ≤ ∑ i ∈ range ell, ∑ _ ∈ range (ell-i), (scalarBound p e + addCharge p e) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Nat.add_le_add_right (scalar_bound p e count hc tap (a i) (b j)) _
    _ = _ := by simp [jetBound,←triangle,Finset.sum_mul]

/-- Fold with the same operation and operands as the numerical evaluator.
Entries carry the callback's own cost as a separate input. -/
def chargedFold {A : Type*} (op : A → A → A) (price : A → A → ℕ) (base : A) :
    (n : ℕ) → (Fin n → A × ℕ) → A × ℕ
  | 0,_ => (base,0)
  | n+1,f =>
    let prev := chargedFold op price base n (fun i => f i.castSucc)
    let x := f (Fin.last n)
    (op prev.1 x.1,prev.2+x.2+price prev.1 x.1)

private theorem fold_value {A : Type*} (op : A → A → A) (price : A → A → ℕ) (base : A)
    (n : ℕ) (f : Fin n → A × ℕ) :
    (chargedFold op price base n f).1=foldEntries op base n (fun i => (f i).1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chargedFold,foldEntries,ih]

private theorem fold_cost {A : Type*} (op : A → A → A) (price : A → A → ℕ) (base : A)
    (n P : ℕ) (cap : ∀ a b,price a b ≤ P) (f : Fin n → A × ℕ) :
    (chargedFold op price base n f).2 ≤ n*P+∑ i,(f i).2 := by
  induction n with
  | zero => simp [chargedFold]
  | succ n ih =>
    rw [chargedFold,Fin.sum_univ_castSucc,Nat.succ_mul]
    have prev := ih (fun i => f i.castSucc)
    have last := cap (chargedFold op price base n (fun i => f i.castSucc)).1 (f (Fin.last n)).1
    dsimp only
    omega

variable {E V Q : Type*} [Fintype E] [Fintype V] [Fintype Q]
    (H : ChildNetwork E V Q Array2) (wire : E ≃ Fin (Fintype.card E))
    (vertex : Fin (Fintype.card (V ⊕ Q)) ≃ (V ⊕ Q))

abbrev Assign (E : Type*) [Fintype E] := Fin (2^Fintype.card E)
abbrev Slot (V Q : Type*) [Fintype V] [Fintype Q] := Fin (Fintype.card (V ⊕ Q))

def leaf (p f e ell : ℕ) (entryWork : Assign E → Slot V Q → ℕ) :=
  chargedFold (jetAdd p) (fun _ _ => ell*addCharge p e) (fun _ _ => 0) _ fun x : Assign E =>
    chargedFold (product p e (taps f e).length ell (index f e))
      (jetCharge p e (taps f e).length ell (index f e)) jetOne _ fun v : Slot V Q =>
        (LeafLoop.entry H (fun edge => x.val.testBit (wire edge).val) (vertex v),entryWork x v)

theorem leaf_value (p f e ell : ℕ) (entryWork : Assign E → Slot V Q → ℕ) :
    (leaf H wire vertex p f e ell entryWork).1=NativeJet.direct H wire vertex p f e ell := by
  simp only [leaf,NativeJet.direct,fold_value]

theorem leaf_cost (p f e ell : ℕ) (entryWork : Assign E → Slot V Q → ℕ) :
    (leaf H wire vertex p f e ell entryWork).2 ≤
      2^Fintype.card E * (ell*addCharge p e+Fintype.card (V ⊕ Q)*jetBound p e ell) +
        ∑ x, ∑ v, entryWork x v := by
  have ht : (taps f e).length ≤ e := by simpa [taps] using List.length_filter_le f.testBit (List.range e)
  unfold leaf
  refine (fold_cost _ _ _ _ _ (fun _ _ => le_rfl) _).trans ?_
  have inner (x : Assign E) := fold_cost (product p e (taps f e).length ell (index f e))
    (jetCharge p e (taps f e).length ell (index f e)) jetOne _ _ (jet_bound _ _ _ _ ht _)
    (fun v : Slot V Q => (LeafLoop.entry H (fun edge => x.val.testBit (wire edge).val) (vertex v),entryWork x v))
  have sum := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Assign E))) => inner x)
  rw [sum_add_distrib] at sum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  dsimp only at *
  rw [Nat.mul_add,Nat.add_assoc]
  exact Nat.add_le_add_left sum _

/-- Four resident V arrays in the leaf arithmetic and the native multiplier's
input, product, and output vectors. The additional slots allow mask, top,
product temporaries and tap indices. This is a numerical payload model. -/
def payload (p e ell : ℕ) :=
  (4*ell*e + (2*e + NativeIndex.productSize e + e + e) + 8) * width p e

theorem reachable_payload {F ell C s lam} {T : Creation.Input F ell}
    (reach : Creation.Reachable C s lam T) (low : 2^(lam-1) ≤ s) (jet : ell ≤ C*s) :
    payload T.p (4*lam) ell ≤
      (4*(C*s)*(8*s) + 6*(8*s) + 8) *
        (68+2*(C*s*(1+C*s*(40+16*s))*(2*s)+8*s)) := by
  have prec := Creation.reachable_precision_space reach low
  have lamSize : lam ≤ 2*s := by
    rcases lam with _|k
    · omega
    · simp only [Nat.succ_sub_one] at low
      have := Nat.lt_two_pow_self (n:=k)
      omega
  have deg : 4*lam≤8*s := by omega
  have logBound : Nat.clog 2 (4*lam) ≤ 4*lam :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self.le)
  unfold payload width NativeIndex.productSize
  apply Nat.mul_le_mul
  · have dims := Nat.mul_le_mul (Nat.mul_le_mul_left 4 jet) deg
    omega
  · omega

/-- The real leaf threshold supplies the exponential factor. The supplied
entry costs cover arbitrary table callbacks and are summed separately. -/
theorem scheduled_leaf (p f e ell s lam : ℕ) (entryWork : Assign E → Slot V Q → ℕ)
    (hlam : 4 ≤ lam) (hs : 2 ≤ s) (root : Nat.sqrt lam ≤ s)
    (small : Fintype.card E ≤ Creation.leafLimit s lam) :
    ((leaf H wire vertex p f e ell entryWork).2:ℝ) ≤
      Real.exp (3*(s:ℝ)/Real.sqrt lam) *
        ((ell*addCharge p e+Fintype.card (V ⊕ Q)*jetBound p e ell:ℕ):ℝ) +
        ((∑ x, ∑ v,entryWork x v : ℕ):ℝ) := by
  have pos : 0<lam.sqrt := Nat.sqrt_pos.mpr (by omega)
  have threshold : Creation.leafLimit s lam ≤ s/lam.sqrt+1 := by
    unfold Creation.leafLimit
    apply (Nat.div_le_div_right (Nat.sub_le (s+lam.sqrt) 1)).trans
    rw [Nat.add_div_right _ pos]
  have count : (2:ℝ)^Fintype.card E ≤ Real.exp (3*(s:ℝ)/Real.sqrt lam) :=
    (pow_le_pow_right₀ (by norm_num) (small.trans threshold)).trans (direct_leaf_le hlam hs root)
  have cost := leaf_cost H wire vertex p f e ell entryWork
  apply (show ((leaf H wire vertex p f e ell entryWork).2:ℝ) ≤
    ((2^Fintype.card E * (ell*addCharge p e+Fintype.card (V ⊕ Q)*jetBound p e ell) +
      ∑ x,∑ v,entryWork x v : ℕ):ℝ) by exact_mod_cast cost).trans
  push_cast
  gcongr

end ModeCount.NativeLeafCost
