import ModeCount.SourceEntryExpressions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace ModeCount.SourceEntry
open Finset

/-- Sum of a Cartesian word iterator, with the last position advancing fastest.
The zero-row product visits the unique empty word. -/
def cube {R : Type*} [AddCommMonoid R] (width : ℕ) :
    (rows : ℕ) → ((Fin rows → Fin width) → R) → R
  | 0, f => f Fin.elim0
  | n+1, f => (List.ofFn fun i : Fin width => cube width n (fun rest => f (Fin.cons i rest))).sum

theorem cube_sum {R : Type*} [AddCommMonoid R] (width rows : ℕ)
    (f : (Fin rows → Fin width) → R) : cube width rows f = ∑ x, f x := by
  classical
  induction rows with
  | zero => simp [cube,Subsingleton.elim (Fin.elim0 : Fin 0 → Fin width) default]
  | succ n ih =>
    rw [cube,List.sum_ofFn]
    simp_rw [ih]
    rw [← Fintype.sum_prod_type']
    exact (Fin.consEquiv (fun _ : Fin (n+1) => Fin width)).sum_comp f

/-- Reading cell j of the mutable histogram after a digit update. -/
def counter (j : ℕ) (digits : List ℕ) (init : ℕ) : ℕ :=
  digits.foldl (fun acc d => if d ≠ 0 ∧ d-1=j then acc+1 else acc) init

private theorem counter_sum (j : ℕ) (digits : List ℕ) (init : ℕ) :
    counter j digits init = init + (digits.map fun d => if d=j+1 then 1 else 0).sum := by
  induction digits generalizing init with
  | nil => simp [counter]
  | cons x xs ih =>
    change counter j xs (if x≠0 ∧ x-1=j then init+1 else init) = _
    rw [ih]
    by_cases hit : x=j+1
    · subst x; simp [Nat.add_assoc, Nat.add_comm 1]
    · have miss : ¬(x≠0 ∧ x-1=j) := by omega
      simp [miss,hit]

theorem counter_card {rows tags : ℕ} (choices : Fin rows → Fin (tags+1)) (j : Fin tags) :
    counter j.val (List.ofFn (fun i => (choices i).val)) 0 =
      (univ.filter fun r => choices r=j.succ).card := by
  rw [counter_sum,List.map_ofFn,List.sum_ofFn,Finset.card_filter]
  simp only [Nat.zero_add]
  apply sum_congr rfl
  intro i _
  simp [Function.comp_def,Fin.ext_iff,Fin.val_succ]

/-- Split the supplied packet assignment at the actual row-port count. -/
theorem port_slices (ys xs : List Bool) :
    SourceEntryExpr.rowBits (ys++xs) ys.length=ys ∧
    SourceEntryExpr.colBits (ys++xs) ys.length=xs := by
  simp [SourceEntryExpr.rowBits,SourceEntryExpr.colBits]

end ModeCount.SourceEntry
