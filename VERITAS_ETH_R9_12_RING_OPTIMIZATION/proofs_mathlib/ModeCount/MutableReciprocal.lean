import ModeCount.ReciprocalWeights

namespace ModeCount.Hermite
open Finset NativeProduct

private def updateRow (n i : ℕ) (left : ℚ) (factor buf : ℕ → ℚ) : ℕ → ℚ :=
  if left=0 then buf else
    loop (fun k w => addAt w (i+k) (left*factor k)) buf (n-i)

/-- The fresh output buffer and nested i,k loops in functional. -/
def arrayStep (n : ℕ) (state : ℕ → ℚ) (rm : ℚ × ℕ) : ℕ → ℚ :=
  loop (fun i => updateRow n i (state i) (factorEntry rm.1 rm.2)) (fun _ => 0) n

private theorem row_read (n i j : ℕ) (left : ℚ) (factor buf : ℕ → ℚ) :
    updateRow n i left factor buf j =
      buf j + if i≤j ∧ j<n then left*factor (j-i) else 0 := by
  have inner (m : ℕ) :
      loop (fun k w => addAt w (i+k) (left*factor k)) buf m j =
        buf j + if i≤j ∧ j-i<m then left*factor (j-i) else 0 := by
    induction m with
    | zero => simp [loop]
    | succ m ih =>
      rw [loop,addAt,ih]
      by_cases he : j=i+m
      · subst j; simp
      · by_cases hit : i≤j ∧ j-i<m
        · have hit' : i≤j ∧ j-i<m+1 := by omega
          simp [he,hit,hit']
        · have miss : ¬(i≤j ∧ j-i<m+1) := by omega
          simp only [ite_eq_right he, ite_eq_right hit, ite_eq_right miss, add_zero]
  unfold updateRow
  by_cases zero : left=0
  · simp [zero]
  · rw [ite_eq_right zero, inner]
    simp only [show (i≤j ∧ j-i<n-i) ↔ (i≤j ∧ j<n) by omega]

theorem arrayStep_eq (n : ℕ) (state : ℕ → ℚ) (rm : ℚ × ℕ) :
    arrayStep n state rm = factorStep n state rm := by
  funext j
  let f := factorEntry rm.1 rm.2
  let val := fun i => state i * f (j-i)
  have rows (m : ℕ) : loop (fun i => updateRow n i (state i) f) (fun _ => 0) m j =
      ∑ i ∈ range m, if i≤j ∧ j<n then val i else 0 := by
    induction m with
    | zero => simp [loop]
    | succ m ih => rw [loop,row_read,ih,sum_range_succ]
  rw [arrayStep, rows, factorStep]
  by_cases hj : j<n
  · rw [ite_eq_left hj]
    simp only [hj, and_true]
    rw [← Finset.sum_filter]
    have same : (range n).filter (fun i => i≤j) = range (j+1) := by
      ext i; simp only [mem_filter,mem_range]; omega
    rw [same]
  · simp [hj]

theorem array_fold_eq (n : ℕ) (state : ℕ → ℚ) (pairs : List (ℚ × ℕ)) :
    pairs.foldl (arrayStep n) state = pairs.foldl (factorStep n) state := by
  have eq : arrayStep n = factorStep n := by funext v rm; exact arrayStep_eq n v rm
  rw [eq]

end ModeCount.Hermite
