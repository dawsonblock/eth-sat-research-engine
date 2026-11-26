import ModeCount.SparseGroupedWords
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace ModeCount.SparseArrayScan
open Finset SparseGroupedWords
open scoped Classical
noncomputable section

def volume : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0,_ => 1
  | _+1,d => (d 0+1)*volume (Fin.tail d)

def rank : {r : ℕ} → (d : Fin r → ℕ) → Degrees d ≃ Fin (volume d)
  | 0,d => by change Degrees d ≃ Fin 1; exact Equiv.ofUnique _ _
  | _+1,d => (Fin.consEquiv (fun i => Fin (d i+1))).symm.trans
      (((Equiv.refl _).prodCongr (rank (Fin.tail d))).trans finProdFinEquiv)

private theorem rank_cons {r : ℕ} (d : Fin (r+1) → ℕ) (x : Degrees d) :
    (rank d x).val=(rank (Fin.tail d) (Fin.tail x)).val + volume (Fin.tail d)*(x 0).val := rfl

private theorem rank_join {r : ℕ} (d : Fin (r+1) → ℕ) (i : Fin (d 0+1)) (y : Degrees (Fin.tail d)) :
    (rank d (Fin.cons (α:=fun j => Fin (d j+1)) i y)).val=(rank (Fin.tail d) y).val+volume (Fin.tail d)*i.val := by
  rw [rank_cons]
  have t := Fin.tail_cons (α:=fun j => Fin (d j+1)) i y
  rw [t,Fin.cons_zero (α:=fun j => Fin (d j+1)) i y]

def zero {r : ℕ} (d : Fin r → ℕ) : Degrees d := fun _ => ⟨0,Nat.zero_lt_succ _⟩

theorem initial {r : ℕ} (d : Fin r → ℕ) : (rank d (zero d)).val=0 := by
  induction r with
  | zero => exact (rank d (zero d)).eq_zero |> congrArg Fin.val
  | succ r ih => rw [rank_cons]; change (rank _ (zero (Fin.tail d))).val+_*0=0; simp [ih]

/-- The source scans from the last counter toward the first. On a carry
all positions of the exhausted suffix reset to zero. -/
def next : {r : ℕ} → (d : Fin r → ℕ) → Degrees d → Option (Degrees d)
  | 0,_,_ => none
  | _+1,d,x =>
    match next (Fin.tail d) (Fin.tail x) with
    | some y => some (Fin.cons (x 0) y)
    | none => if h : (x 0).val<d 0 then
        some (Fin.cons ⟨(x 0).val+1,Nat.succ_lt_succ h⟩ (zero (Fin.tail d)))
      else none

theorem successor {r : ℕ} (d : Fin r → ℕ) (x : Degrees d) :
    match next d x with
    | none => (rank d x).val+1=volume d
    | some y => (rank d y).val=(rank d x).val+1 := by
  induction r with
  | zero =>
    change (rank d x).val+1=1
    have := (rank d x).isLt
    change _ < 1 at this
    omega
  | succ r ih =>
    specialize ih (Fin.tail d) (Fin.tail x)
    cases step : next (Fin.tail d) (Fin.tail x) with
    | some y =>
      rw [step] at ih
      simp only [next,step]
      rw [rank_join d (x 0) y,rank_cons d x]
      omega
    | none =>
      rw [step] at ih
      by_cases inc : (x 0).val<d 0
      · simp only [next,step,dif_pos inc]
        rw [rank_join d _ (zero (Fin.tail d)),rank_cons d x,initial]
        simp only [Nat.zero_add,Nat.mul_add,Nat.mul_one]
        omega
      · simp only [next,step,dif_neg inc,rank_cons]
        have := (x 0).isLt
        have last : (x 0).val=d 0 := by omega
        simp only [volume,last,Nat.add_mul,Nat.one_mul]
        rw [Nat.mul_comm (volume _)]
        omega

/-- The ordered rank list is the entire concrete walk, including its exit.
No successful or rejected array can repeat. -/
theorem next_at {r : ℕ} (d : Fin r → ℕ) (j : Fin (volume d)) :
    next d ((rank d).symm j) =
      if h : j.val+1<volume d then some ((rank d).symm ⟨j.val+1,h⟩) else none := by
  have step := successor d ((rank d).symm j)
  rw [Equiv.apply_symm_apply] at step
  cases op : next d ((rank d).symm j) with
  | none =>
    rw [op] at step
    rw [dif_neg (by omega)]
  | some y =>
    rw [op] at step
    have hy := (rank d y).isLt
    rw [dif_pos (by omega)]
    congr 1
    exact (rank d).apply_eq_iff_eq_symm_apply.mp (Fin.ext step)

def scanSum {r : ℕ} {A : Type*} [AddCommMonoid A] (d : Fin r → ℕ) (f : Degrees d → A) :=
  (List.ofFn (fun j => f ((rank d).symm j))).sum

theorem scan_sum {r : ℕ} {A : Type*} [AddCommMonoid A] (d : Fin r → ℕ) (f : Degrees d → A) :
    scanSum d f=∑ x : Degrees d, f x := by
  rw [scanSum,List.sum_ofFn]
  exact (rank d).symm.sum_comp f

end
end ModeCount.SparseArrayScan
