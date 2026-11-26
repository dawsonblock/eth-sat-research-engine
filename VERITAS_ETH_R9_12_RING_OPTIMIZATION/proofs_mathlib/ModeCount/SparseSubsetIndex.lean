import Mathlib.Tactic
import ModeCount.ResultLoopExpressions
import Mathlib.Data.Nat.Choose.Sum

namespace ModeCount.SparseSubsetIndex
open Finset

/-- True selects the current occurrence. Trying inclusion first gives the
lexicographic order of the increasing lists of selected positions. -/
def subsets : ℕ → ℕ → List (List Bool)
  | 0,k => if k=0 then [[]] else []
  | n+1,0 => (subsets n 0).map (false :: ·)
  | n+1,k+1 => (subsets n k).map (true :: ·) ++ (subsets n (k+1)).map (false :: ·)

theorem length (n k : ℕ) : (subsets n k).length=n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [subsets]
  | succ n ih => cases k <;> simp [subsets,ih,Nat.choose_succ_succ]

theorem membership (n k : ℕ) (bits : List Bool) :
    bits∈subsets n k ↔ bits.length=n ∧ bits.count true=k := by
  induction n generalizing k bits with
  | zero => cases bits <;> cases k <;> simp [subsets]
  | succ n ih =>
    cases k <;> cases bits with
    | nil => simp [subsets]
    | cons b tail => cases b <;> simp [subsets,ih,List.count_cons]

theorem unique (n k : ℕ) : (subsets n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [subsets]
  | succ n ih =>
    cases k with
    | zero => exact (ih _).map List.cons_injective
    | succ k =>
      exact List.nodup_append.mpr ⟨(ih _).map List.cons_injective,(ih _).map List.cons_injective,
        by simp [List.disjoint_left]⟩

/-- The branch block size is precisely the binomial queried before the
while loop skips a position in sparse.subset_unrank. Throws away padding. -/
def decode : ℕ → ℕ → ℕ → Option (List Bool)
  | 0,k,r => if k=0 ∧ r=0 then some [] else none
  | n+1,0,r => (decode n 0 r).map (false :: ·)
  | n+1,k+1,r =>
    let block := n.choose k
    if r < block then (decode n k r).map (true :: ·)
    else (decode n (k+1) (r-block)).map (false :: ·)

theorem decode_eq (n k r : ℕ) : decode n k r=(subsets n k)[r]? := by
  induction n generalizing k r with
  | zero => cases k <;> cases r <;> simp [decode,subsets]
  | succ n ih =>
    cases k with
    | zero => simp [decode,subsets,ih]
    | succ k =>
      by_cases h : r<n.choose k
      · rw [decode,if_pos h,subsets,List.getElem?_append_left (by simpa [length] using h)]
        simp [ih]
      · rw [decode,if_neg h,subsets,List.getElem?_append_right (by simpa [length] using Nat.le_of_not_gt h)]
        simp [ih,length]

/-- Summing over the entire binary word range contributes every subset once;
out-of-range words have zero tensor entries. Includes the zero-bit case. -/
theorem wire_sum {A : Type*} [AddCommMonoid A] (n k : ℕ) (f : List Bool → A)
    (valid : 0<n.choose k) :
    (∑ r ∈ range (2^(ResultLoop.wires (n.choose k))), ((decode n k r).map f).getD 0) =
      ((subsets n k).map f).sum := by
  unfold ResultLoop.wires
  let l := subsets n k
  have bound : l.length ≤ 2^(n.choose k-1).size := by
    rw [show l.length=n.choose k from length ..]
    have := Nat.lt_size_self (n.choose k-1)
    omega
  simp_rw [decode_eq]
  change (∑ r ∈ range _, ((l[r]?).map f).getD 0) = _
  rw [←Finset.sum_subset (range_mono bound) (fun i _ hi => by
    have out : l.length ≤ i := by simpa using hi
    simp [List.getElem?_eq_none out])]
  rw [Finset.sum_range]
  simp [List.getElem?_eq_getElem,←List.sum_ofFn,l]

end ModeCount.SparseSubsetIndex
