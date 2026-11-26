import ModeCount.GreedyHashes
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

namespace ModeCount.ClauseParity

abbrev Monomial (n : ℕ) := Finset (Fin n)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

def term (x : Fin n → Bool) (s : Monomial n) : ZMod 2 :=
  if ∀ i∈s, x i=true then 1 else 0

def evaluate (x : Fin n → Bool) (ms : List (Monomial n)) : ZMod 2 := (ms.map (term x)).sum

private theorem inserted (x : Fin n → Bool) (s : Monomial n) (i : Fin n) :
    term x (insert i s)=bit (x i)*term x s := by
  cases h : x i <;> simp [term,bit,h]

/-- The source starts with the negative literals' variable set and doubles
the term list once per positive literal. Duplicate monomials remain in the
list until parity folding. -/
def expand : List (Fin n) → List (Monomial n) → List (Monomial n)
  | [], ms => ms
  | i::is, ms => expand is (ms ++ ms.map (insert i))

private theorem expand_eval (xs : List (Fin n)) (ms : List (Monomial n)) (x : Fin n → Bool) :
    evaluate x (expand xs ms) =
      if ∀ i∈xs, x i=false then evaluate x ms else 0 := by
  induction xs generalizing ms with
  | nil => simp [expand]
  | cons i is ih =>
    rw [expand,ih]
    have ext : evaluate x (ms ++ ms.map (insert i))=(1+bit (x i))*evaluate x ms := by
      simp only [evaluate,List.map_append,List.sum_append,List.map_map,one_add_mul]
      congr 1
      induction ms with
      | nil => simp
      | cons m tail rec => simp [inserted,Function.comp_def,mul_add] at rec ⊢; exact rec
    rw [ext]
    cases e : x i <;> by_cases rest : ∀ j∈is,x j=false <;>
      simp [e,rest,bit,CharTwo.add_self_eq_zero]

theorem clause_value (positive : List (Fin n)) (negative : Monomial n) (x : Fin n → Bool) :
    evaluate x (expand positive [negative]) =
      if (∀ i∈positive,x i=false) ∧ (∀ i∈negative,x i=true) then 1 else 0 := by
  rw [expand_eval]
  simp only [evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,term]
  split_ifs <;> simp_all

/-- Removing a repeated monomial when its parity changes back to zero is
the value semantics of the source dictionary's XOR update. -/
def toggle (s : Finset (Monomial n)) (m : Monomial n) :=
  if m∈s then s.erase m else insert m s

def foldTerms (ms : List (Monomial n)) := ms.foldl toggle ∅

private theorem toggle_sum (x : Fin n → Bool) (s : Finset (Monomial n)) (m : Monomial n) :
    ∑ t∈toggle s m, term x t = (∑ t∈s, term x t)+term x m := by
  by_cases h : m∈s
  · rw [toggle,if_pos h,←Finset.sum_erase_add _ _ h]
    simp [add_assoc,CharTwo.add_self_eq_zero]
  · simp [toggle,h,add_comm]

theorem fold_correct (x : Fin n → Bool) (ms : List (Monomial n)) :
    ∑ t∈foldTerms ms, term x t = evaluate x ms := by
  have aux (s : Finset (Monomial n)) : ∑ t∈ms.foldl toggle s,term x t =
      (∑ t∈s,term x t)+evaluate x ms := by
    induction ms generalizing s with
    | nil => simp [evaluate]
    | cons m ms ih => simp [ih,toggle_sum,evaluate,add_assoc]
  simpa [foldTerms] using aux ∅

theorem row_equation (x : Fin n → Bool) (selected : List ι) (clauses : ι → List (Monomial n)) :
    ∑ t∈foldTerms (selected.flatMap clauses), term x t =
      (selected.map fun c => evaluate x (clauses c)).sum := by
  rw [fold_correct]
  induction selected with
  | nil => rfl
  | cons i rest ih => simpa [evaluate] using congrArg (evaluate x (clauses i) + ·) ih

end ModeCount.ClauseParity
