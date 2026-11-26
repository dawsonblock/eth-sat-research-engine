import ModeCount.CNFPositions

namespace ModeCount.CNFPositions
open SourceCNF Finset
open scoped Classical
noncomputable section

private def clean (c : Finset ℤ) := c≠∅ ∧ ¬∃ z∈c, -z∈c

private theorem shape (raw : List (List ℤ)) (acc : Finset (Finset ℤ))
    (good : ∀ c∈acc,clean c) :
    normalizeFrom raw acc={∅} ∨ ∀ c∈normalizeFrom raw acc,clean c := by
  induction raw generalizing acc with
  | nil => exact Or.inr good
  | cons c rows ih =>
    dsimp only [normalizeFrom]
    split_ifs with taut empty
    · exact ih acc good
    · exact Or.inl rfl
    · exact ih _ (fun s mem => (mem_insert.mp mem).elim (fun eq => eq ▸ ⟨empty,taut⟩) (good s))

private def sortedTerms (c : Finset ℤ) := c.toList.mergeSort (fun x y =>
  decide ((x.natAbs < y.natAbs) ∨ (x.natAbs = y.natAbs ∧ x ≤ y)))
private def display (q : Finset (Finset ℤ)) := (q.toList.map sortedTerms).mergeSort

private theorem terms_exact (c : Finset ℤ) : (sortedTerms c).toFinset=c := by
  rw [sortedTerms,List.toFinset_eq_of_perm _ _ (List.mergeSort_perm _ _)]; simp

private theorem display_set (q : Finset (Finset ℤ)) : ((display q).map List.toFinset).toFinset=q := by
  ext c
  simp [display,terms_exact]

private theorem collect (raw : List (List ℤ)) (acc : Finset (Finset ℤ))
    (valid : ∀ r∈raw,clean r.toFinset) :
    normalizeFrom raw acc=acc∪(raw.map List.toFinset).toFinset := by
  induction raw generalizing acc with
  | nil => simp [normalizeFrom]
  | cons c tail ih =>
    have h := valid c (by simp)
    dsimp only [normalizeFrom]
    rw [if_neg h.2,if_neg h.1,ih _ (fun r mem => valid r (by simp [mem]))]
    ext; simp

/-- count_fixed_density normalizes before calling encode, which normalizes
again. The ordered signed clauses seen by both calls coincide exactly. -/
theorem canonical_twice (raw : List (List ℤ)) : canonical (canonical raw)=canonical raw := by
  let q := normalizeFrom raw ∅
  change display (normalizeFrom (display q) ∅)=display q
  apply congrArg display
  rcases shape raw ∅ (by simp) with empty | cleanRows
  · change q={∅} at empty
    rw [empty]
    simp [display,sortedTerms,normalizeFrom]
  · have good (r : List ℤ) (mem : r∈display q) : clean r.toFinset := by
      apply cleanRows
      rw [← show ((display q).map List.toFinset).toFinset=normalizeFrom raw ∅ from display_set q]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,mem,rfl⟩)
    rw [collect _ _ good,display_set,empty_union]

private theorem size_le (raw : List (List ℤ)) (acc : Finset (Finset ℤ)) :
    (normalizeFrom raw acc).card≤acc.card+raw.length := by
  induction raw generalizing acc with
  | nil => simp [normalizeFrom]
  | cons c tail ih =>
    dsimp only [normalizeFrom]
    split_ifs
    · have := ih acc; simp only [List.length_cons]; omega
    · simp only [card_singleton,List.length_cons]; omega
    · have := ih (insert c.toFinset acc)
      have := card_insert_le c.toFinset acc
      simp only [List.length_cons]; omega

theorem normalized_clause_count (raw : List (List ℤ)) : (canonical raw).length≤raw.length := by
  simpa [canonical] using size_le raw ∅

private theorem width_le (k : ℕ) (raw : List (List ℤ)) (acc : Finset (Finset ℤ))
    (width : ∀ c∈raw,c.length≤k) (prior : ∀ c∈acc,c.card≤k) :
    ∀ c∈normalizeFrom raw acc,c.card≤k := by
  induction raw generalizing acc with
  | nil => exact prior
  | cons c tail ih =>
    have next := ih (width:=fun r mem => width r (by simp [mem]))
    dsimp only [normalizeFrom]
    split_ifs
    · exact next acc prior
    · simp
    · apply next
      intro r mem
      rcases mem_insert.mp mem with rfl|old
      · exact c.toFinset_card_le.trans (width c (by simp))
      · exact prior r old

theorem normalized_width (k : ℕ) (raw : List (List ℤ)) (width : ∀ c∈raw,c.length≤k) :
    ∀ c∈canonical raw,c.length≤k := by
  intro c mem
  change c∈display (normalizeFrom raw ∅) at mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp mem)
  simpa [sortedTerms] using width_le k raw ∅ width (by simp) s (Finset.mem_toList.mp hs)

end
end ModeCount.CNFPositions
