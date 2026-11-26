import ModeCount.RabinWord
import ModeCount.FieldSearchExpressions

namespace ModeCount.FieldControl
open BinaryPolynomial FieldSourceExpr RabinWord

private theorem due_iff (d j : ℕ) (pos : 0<j) : due d j=true ↔ j ∣ d ∧ j<d := by
  rw [due,decide_eq_true_eq,←Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h,l,_⟩; exact ⟨h,l⟩
  · rintro ⟨⟨n,rfl⟩,lt⟩
    have big : 1<n := by
      by_contra! le
      interval_cases n <;> simp_all
    exact ⟨dvd_mul_right ..,lt,by simpa [Nat.mul_div_cancel_left _ pos] using big⟩

/-- The short-circuiting source loop. The residue x is computed once. -/
def walk (f d x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, y => y == x
  | n+1, k, y =>
    let z := square y f
    if due d (k+1) && reject z x f then false else walk f d x n (k+1) z

def early (f d : ℕ) := walk f d (remainder 2 f) d 0 (remainder 2 f)

private theorem go (d f n k : ℕ) :
    ((state f d k).2 && walk f d (remainder 2 f) n k (state f d k).1) =
      ((state f d (k+n)).2 && ((state f d (k+n)).1 == remainder 2 f)) := by
  induction n generalizing k with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,show k+(n+1)=k+1+n by omega,←ih (k+1)]
    let z := square (state f d k).1 f
    let x := remainder 2 f
    let testG := decide (gcdSteps f.size (z ^^^ x) f = 1)
    change ((state f d k).2 && (if due d (k+1) && reject z x f then false else walk f d x n (k+1) z)) =
      (((state f d k).2 && (if k+1 ∣ d ∧ k+1<d then testG else true)) && walk f d x n (k+1) z)
    by_cases g : k+1 ∣ d ∧ k+1<d
    · have on := (due_iff d (k+1) (by omega)).mpr g
      by_cases ok : gcdSteps f.size (z ^^^ x) f=1 <;> simp [on,g,testG,reject,ok,Bool.and_assoc]
    · have off : due d (k+1)=false := Bool.eq_false_iff.mpr fun h => g ((due_iff _ _ (by omega)).mp h)
      simp [off,g]

theorem early_eq (f d : ℕ) : early f d=test f d := by
  simpa [early,test,state] using go d f d 0

def scanSource (d : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k+1, low => if early (candidate d low) d then some low else scanSource d k (low+2)

theorem scan_eq (d k low : ℕ) : scanSource d k low=RabinWord.scan d k low := by
  induction k generalizing low with
  | zero => rfl
  | succ k ih => simp [scanSource,RabinWord.scan,candidate,early_eq,ih]

/-- The validation branches before the loop are satisfied at every admitted
odd candidate. Includes the signed degree check for nonpositive degrees. -/
theorem candidate_guards (d low : ℕ) (hd : 1<d) (small : low<2^d) (odd : low%2=1) :
    let f := candidate d low
    f≠0 ∧ f.log2=d ∧ 0<f.log2 ∧ f%2=1 ∧ f >>> d=1 := by
  let f := candidate d low
  have sem := candidate_decode d low small
  have nz : f ≠ 0 := by
    intro h; change decode f=_ at sem; rw [h,decode_zero] at sem
    exact ((FieldSearch.monic d low).map Creation.modTwo).ne_zero sem.symm
  have deg : f.log2=d := by
    rw [←natDegree nz]
    change (decode ((1 <<< d) ||| low)).natDegree=d
    rw [sem,(FieldSearch.monic d low).natDegree_map,FieldSearch.degree]
  have bit : f.testBit 0=true := by
    simp [f,candidate,Nat.shiftLeft_eq,odd]
  refine ⟨nz,deg,(show 0<f.log2 by rw [deg]; omega),Nat.mod_two_eq_one_iff_testBit_zero.mpr bit,?_⟩
  change f >>> d=1
  rw [Nat.shiftRight_eq_div_pow]
  have hi := Nat.lt_log2_self (n:=f)
  have lo := Nat.log2_self_le nz
  rw [deg,pow_succ] at hi
  rw [deg] at lo
  exact Nat.div_eq_of_lt_le (by simpa using lo) (by simpa [Nat.mul_comm] using hi)

def firstSource (d : ℕ) := scanSource d (2^(d-1)) 1

theorem source_spec (d : ℕ) (hd : 0<d) : firstSource d=FieldSearch.search d :=
  (scan_eq d _ _).trans (firstLow_spec d hd)

/-- The candidate index is evaluated by a terminating integer program. -/
def selectedLow (s : ℕ) (hs : 2 ≤ s) : ℕ :=
  (firstSource (4*(s-1).size)).get (by
    have pos : 0<(s-1).size := Nat.size_pos.mpr (by omega)
    obtain ⟨l,eq⟩ := FieldSearch.found s hs
    rw [source_spec _ (by omega),eq]; rfl)

noncomputable def field (s : ℕ) (hs : 2 ≤ s) : CNFField.Data s := by
  let d := 4*(s-1).size
  have pos : 0<d := Nat.mul_pos (by decide) (Nat.size_pos.mpr (by omega))
  let low := selectedLow s hs
  have chosen : FieldSearch.search d=some low := by
    rw [←source_spec _ pos]
    exact Option.eq_some_of_isSome _
  have ir := FieldSearch.selected _ _ pos chosen
  refine ⟨FieldSearch.candidate d low,FieldSearch.monic _ _,?_,ir,?_⟩
  · rwa [FieldSearch.degree]
  · rw [Polynomial.degree_eq_natDegree ir.ne_zero,(FieldSearch.monic _ _).natDegree_map,FieldSearch.degree]

end ModeCount.FieldControl
