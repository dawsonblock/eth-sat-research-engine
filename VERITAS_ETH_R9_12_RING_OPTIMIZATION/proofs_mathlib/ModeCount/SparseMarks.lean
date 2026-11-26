import ModeCount.SparseInsertions

namespace ModeCount.SparseMarks
open Finset SourceCNF SparseTraversal SparseInsertions
open scoped Classical
noncomputable section

def child (S : ClauseSet) (c : ℕ) (H : Clause) (right : Bool) :=
  if right then splitB S c H else splitA S c H

def marks (old S next : ClauseSet) := old ∩ next ∪ (next \ S)

def Degree (M : ℕ) (marked : ClauseSet) :=
  ∀ (U : Clause) (j : ℕ), 0<U.card → U.card<j →
    (selected marked j U).card < 2*M^(j-U.card)

theorem prior_degree {S : ClauseSet} {H U : Clause} {M c j : ℕ} (hm : 2≤M)
    (step : pick S M=some (c,H)) (pos : 0<U.card) (proper : U.card<j)
    (before : j<c ∨ j=c ∧ H.card<U.card) :
    (selected S j U).card<M^(j-U.card) := by
  by_contra! many
  have nonzero := (Nat.pow_pos (n:=j-U.card) (by omega : 0<M)).trans_le many
  obtain ⟨C,member⟩ := card_pos.mp nonzero
  obtain ⟨inside,size,sub⟩ := mem_filter.mp member
  have cand : (j,U)∈candidates S M := mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨C,inside,mem_image.mpr ⟨U,mem_powerset.mpr sub,by simp [size]⟩⟩,pos,proper,many⟩
  apply (picked_priority step cand).not_gt
  rcases before with lt|⟨rfl,lt⟩
  · exact List.cons_lt_cons_iff.mpr (Or.inl (by exact_mod_cast lt))
  · apply List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,?_⟩)
    apply List.cons_lt_cons_iff.mpr (Or.inl ?_)
    have : j-U.card<j-H.card := by omega
    exact_mod_cast this

theorem petal_degree {S : ClauseSet} {H U : Clause} {M c j : ℕ} (hm : 2≤M)
    (step : pick S M=some (c,H)) (pos : 0<U.card) (proper : U.card<j)
    (width : j=c-H.card) :
    (selected (petals S c H) j U).card<M^(j-U.card) := by
  let family := selected (petals S c H) j U
  by_cases empty : family=∅
  · change family.card<_
    simpa [empty] using Nat.pow_pos (n:=j-U.card) (by omega : 0<M)
  obtain ⟨P,hp⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨C,hC,eq⟩ := mem_image.mp (mem_filter.mp hp).1
  have dis : Disjoint H U := by
    apply Finset.disjoint_left.mpr
    intro z hz hu
    have h := (mem_filter.mp hp).2.2 hu
    rw [←eq] at h
    exact (mem_sdiff.mp h).2 hz
  have size := card_union_of_disjoint dis
  have ch := (picked hm step).proper
  have bound := prior_degree (U:=H∪U) hm step (by omega) (by omega) (Or.inr ⟨rfl,by omega⟩)
  have number : family.card≤(selected S c (H∪U)).card := by
    apply card_le_card_of_injOn (fun P => P ∪ H)
    · intro Q hQ
      obtain ⟨D,hd,eq⟩ := mem_image.mp (mem_filter.mp hQ).1
      obtain ⟨hd',wd,sub⟩ := mem_filter.mp hd
      have same : Q ∪ H=D := by rw [←eq,sdiff_union_of_subset sub]
      change Q ∪ H ∈ selected S c (H∪U)
      rw [same]
      exact mem_filter.mpr ⟨hd',wd,union_subset sub (by
        intro z hz; have mem := (mem_filter.mp hQ).2.2 hz
        rw [←eq] at mem; exact (mem_sdiff.mp mem).1)⟩
    · intro A ha B hb eq
      have restore (Q : Clause) (hq : Q∈family) : (Q∪H)\H=Q := by
        obtain ⟨D,_,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
        ext z; simp; tauto
      exact (restore _ ha).symm.trans ((congrArg (· \ H) eq).trans (restore _ hb))
  have loss : c-(H∪U).card=j-U.card := by omega
  exact number.trans_lt (loss ▸ bound)

private theorem mono {S T : ClauseSet} (sub : S⊆T) (j : ℕ) (U : Clause) :
    selected S j U⊆selected T j U := fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

/-- The strict marked-degree invariant survives the selected and normalized split. -/
theorem preserve {S old : ClauseSet} {M c : ℕ} {H : Clause} (hm : 2≤M)
    (red : Reduced S) (step : pick S M=some (c,H)) (inside : old⊆S) (good : Degree M old)
    (right : Bool) : Degree M (marks old S (child S c H right)) := by
  intro U j pos proper
  let next := child S c H right
  let new := next \ S
  let fresh := selected new j U
  have sub : selected (marks old S next) j U ⊆ selected old j U ∪ fresh := by
    intro Q h
    obtain ⟨which,props⟩ := mem_filter.mp h
    rcases mem_union.mp which with kept|added
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_inter.mp kept).1,props⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨added,props⟩)
  by_cases z : fresh=∅
  · rw [z,union_empty] at sub
    exact (card_le_card sub).trans_lt (good U j pos proper)
  obtain ⟨P,hp⟩ := nonempty_iff_ne_empty.mpr z
  obtain ⟨added,sz,_⟩ := mem_filter.mp hp
  obtain ⟨a,b,_,sizes,_⟩ := split_changes red step hm
  have v := picked hm step
  have threshold : 0<M^(j-U.card) := Nat.pow_pos (by omega)
  have bounds : j<c ∧ fresh.card≤M^(j-U.card) := by
    cases right with
    | false =>
      have e : new={H} := a
      rw [e] at added
      obtain rfl := mem_singleton.mp added
      refine ⟨sz ▸ v.proper,?_⟩
      have le := card_le_card (filter_subset (fun Q : Clause => Q.card=j ∧ U⊆Q) new)
      change fresh.card≤new.card at le
      rw [e,card_singleton] at le
      omega
    | true =>
      have e : new=petals S c H ∪ (units H \ S) := b
      have onlyP : fresh⊆selected (petals S c H) j U := by
        intro Q h
        obtain ⟨mem,wd,inc⟩ := mem_filter.mp h
        rw [e] at mem
        rcases mem_union.mp mem with p|unit
        · exact mem_filter.mpr ⟨p,wd,inc⟩
        · obtain ⟨l,_,rfl⟩ := mem_image.mp (mem_sdiff.mp unit).1
          simp only [card_singleton] at wd; omega
      have width := (sizes _ (mem_filter.mp (onlyP hp)).1).symm.trans sz
      refine ⟨by have := v.nonempty; omega,?_⟩
      exact ((card_le_card onlyP).trans_lt (petal_degree hm step pos proper width.symm)).le
  have oldBound := (card_le_card (mono inside j U)).trans_lt (prior_degree hm step pos proper (Or.inl bounds.1))
  have sum := (card_le_card sub).trans (card_union_le ..)
  change (selected (marks old S next) j U).card<_
  omega

end
end ModeCount.SparseMarks
