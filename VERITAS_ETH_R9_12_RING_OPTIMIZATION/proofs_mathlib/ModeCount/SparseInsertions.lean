import ModeCount.SparseTraversal

namespace ModeCount.SparseInsertions
open Finset SourceCNF SparseTraversal
open scoped Classical
noncomputable section

def ProperClause (C : Clause) := ∀ z∈C, -z∉C
def Reduced (S : ClauseSet) :=
  (∀ C∈S, ProperClause C) ∧ ∀ C∈S, ∀ D∈S, D⊆C → D=C

theorem normalized (T : ClauseSet) : Reduced (antichain T) := by
  constructor
  · intro C hc z hz hn
    exact (mem_filter.mp (mem_filter.mp hc).1).2 ⟨z,hz,hn⟩
  · intro C hc D hd sub
    by_contra ne
    exact (mem_filter.mp hc).2 ⟨D,(mem_filter.mp hd).1,ne,sub⟩

private theorem survives {C : Clause} {raw : ClauseSet} (h : C∈raw) (ok : ProperClause C)
    (least : ∀ D∈raw, D⊆C → D=C) : C∈antichain raw := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,?_⟩,?_⟩
  · rintro ⟨z,hz,hn⟩; exact ok z hz hn
  · rintro ⟨D,hd,ne,sub⟩; exact ne (least D (mem_filter.mp hd).1 sub)

def petals (S : ClauseSet) (c : ℕ) (H : Clause) := (selected S c H).image (· \ H)
def units (H : Clause) : ClauseSet := H.image fun z => {-z}

private theorem old_excluded {S : ClauseSet} {C D X : Clause} (r : Reduced S)
    (hc : C∈S) (hd : D∈S) (small : X.card<C.card) (sub : X⊆C) : ¬ D⊆X := by
  intro h
  have eq := r.2 C hc D hd (h.trans sub)
  have le := card_le_card h
  exact small.not_ge (eq ▸ le)

private theorem petal_size {S : ClauseSet} {c : ℕ} {H C : Clause} (hc : C∈selected S c H) :
    (C\H).card=c-H.card := by
  obtain ⟨_,eq,sub⟩ := mem_filter.mp hc
  rw [card_sdiff_of_subset sub,eq]

private theorem petals_count (S : ClauseSet) (c : ℕ) (H : Clause) :
    (petals S c H).card=(selected S c H).card := by
  apply card_image_of_injOn
  intro C hc D hd eq
  have hC := (mem_filter.mp hc).2.2
  have hD := (mem_filter.mp hd).2.2
  change C\H=D\H at eq
  calc C = C\H ∪ H := (sdiff_union_of_subset hC).symm
       _ = D := eq ▸ sdiff_union_of_subset hD

private theorem cover_new {S : ClauseSet} {C : Clause} {raw new : ClauseSet} (r : Reduced S)
    (old : C∈S) (member : C∈raw) (fromOld : ∀ D∈raw,D∉new → D∈S)
    (kept : ∀ D∈new,D∈antichain raw) (gone : C∉antichain raw) :
    ∃ D∈antichain raw \ S, D ⊂ C := by
  by_contra! none
  apply gone (survives member (r.1 _ old) ?_)
  intro D hd sub
  by_contra ne
  have outside : D∉S := fun h => ne (r.2 C old D h sub)
  have fresh : D∈new := by by_contra nh; exact outside (fromOld D hd nh)
  exact none D (mem_sdiff.mpr ⟨kept D fresh,outside⟩) (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)

/-- Exact changes between normalized states. Marks may be assigned to these
set differences; a unit already present receives no second mark. -/
theorem split_changes {S : ClauseSet} {c M : ℕ} {H : Clause} (r : Reduced S)
    (chosen : pick S M=some (c,H)) (hm : 2≤M) :
    splitA S c H \ S = {H} ∧
    splitB S c H \ S = petals S c H ∪ (units H \ S) ∧
    M^(c-H.card) ≤ (petals S c H).card ∧
    (∀ P∈petals S c H, P.card=c-H.card) ∧
    ∀ child∈[splitA S c H,splitB S c H],∀ C∈S \ child,∃ D∈child \ S,D ⊂ C := by
  have v := picked hm chosen
  have sel : (c,H)∈candidates S M := by
    have := List.mem_of_mem_head? (show (c,H)∈_ from chosen)
    simpa [pick] using this
  have threshold := (mem_filter.mp sel).2.2.2
  obtain ⟨Q,hQ⟩ := card_pos.mp (show 0<(selected S c H).card by have := v.multiple; omega)
  obtain ⟨qo,qsize,core⟩ := mem_filter.mp hQ
  have hsmall : H.card<Q.card := qsize ▸ v.proper
  have coreFresh : H∉S := fun inS => old_excluded r qo inS hsmall core Subset.rfl
  have aKept : H∈splitA S c H := by
    apply survives (mem_insert_self ..) (fun z hz => fun hn => r.1 Q qo z (core hz) (core hn))
    intro D hd sub
    rcases mem_insert.mp hd with eq|old
    · exact eq
    · exact (old_excluded r qo (mem_sdiff.mp old).1 hsmall core sub).elim
  let p := petals S c H
  let u := units H
  have fromB {D} (hd : D∈rightSide S c H) : D∈S \ selected S c H ∨ D∈p ∨ D∈u := by
    simpa only [rightSide,mem_union,or_assoc,p,u,petals,units] using hd
  have rawB {D} (h : D∈p ∨ D∈u) : D∈rightSide S c H := by
    change D∈(_ ∪ p ∪ u)
    simp only [mem_union,or_assoc]; exact Or.inr h
  have psize {P} (hp : P∈p) : P.card=c-H.card := by
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hp
    exact petal_size hc
  have pSmall {C} (hc : C∈selected S c H) : (C\H).card<C.card := by
    have h := petal_size hc
    have e := (mem_filter.mp hc).2.1
    have := v.nonempty; have := v.proper; omega
  have pFresh {P} (hp : P∈p) : P∉S := by
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hp
    exact fun h => old_excluded r (mem_filter.mp hc).1 h (pSmall hc) sdiff_subset Subset.rfl
  have noEmpty : ∅∉S := fun h => old_excluded r qo h hsmall core (empty_subset _)
  have unitClean (z : ℤ) (hz : z∈H) : ProperClause {-z} := by
    intro w hw hn
    have eq := mem_singleton.mp hw
    have eq' := mem_singleton.mp hn
    have bad : -z=z := by omega
    exact r.1 _ qo z (core hz) (by rw [bad]; exact core hz)
  have keepP {P} (hp : P∈p) : P∈splitB S c H := by
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hp
    obtain ⟨old,eq,sub⟩ := mem_filter.mp hc
    apply survives (rawB (Or.inl hp)) (fun z hz hn => r.1 _ old z (mem_sdiff.mp hz).1 (mem_sdiff.mp hn).1)
    intro D hd inc
    rcases fromB hd with h|h|h
    · exact (old_excluded r old (mem_sdiff.mp h).1 (pSmall hc) sdiff_subset inc).elim
    · exact eq_of_subset_of_card_le inc (by rw [petal_size hc,psize h])
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (r.1 _ old z (sub hz) (mem_sdiff.mp (inc (mem_singleton_self _))).1).elim
  have keepU {U} (hu : U∈u) : U∈splitB S c H := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    apply survives (rawB (Or.inr hu)) (unitClean z hz)
    intro D hd inc
    rcases (Finset.subset_singleton_iff.mp inc) with e|e
    · subst D
      rcases fromB hd with old|pet|unit
      · exact (noEmpty (mem_sdiff.mp old).1).elim
      · have := psize pet; simp at this; have := v.proper; omega
      · obtain ⟨w,_,eq⟩ := mem_image.mp unit; simp at eq
    · exact e
  have source {T : ClauseSet} {C} (h : C∈antichain T) := (mem_filter.mp (mem_filter.mp h).1).1
  refine ⟨?_,?_,(petals_count S c H ▸ threshold),fun _ h => psize h,?_⟩
  · ext D
    constructor
    · intro h
      rcases mem_insert.mp (source (mem_sdiff.mp h).1) with eq|old
      · exact mem_singleton.mpr eq
      · exact ((mem_sdiff.mp h).2 (mem_sdiff.mp old).1).elim
    · intro h; obtain rfl := mem_singleton.mp h; exact mem_sdiff.mpr ⟨aKept,coreFresh⟩
  · ext D
    constructor
    · intro h
      rcases fromB (source (mem_sdiff.mp h).1) with old|hp|hu
      · exact ((mem_sdiff.mp h).2 (mem_sdiff.mp old).1).elim
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,(mem_sdiff.mp h).2⟩)
    · intro h
      rcases mem_union.mp h with hp|hu
      · exact mem_sdiff.mpr ⟨keepP hp,pFresh hp⟩
      · exact mem_sdiff.mpr ⟨keepU (mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2⟩
  · intro child hh C hc
    obtain ⟨old,gone⟩ := mem_sdiff.mp hc
    rcases List.mem_cons.mp hh with e|single
    · subst child
      by_cases hit : C∈selected S c H
      · exact ⟨H,mem_sdiff.mpr ⟨aKept,coreFresh⟩,Finset.ssubset_iff_subset_ne.mpr
          ⟨(mem_filter.mp hit).2.2,fun eq => by have := v.proper; have := (mem_filter.mp hit).2.1; subst C; omega⟩⟩
      · apply cover_new (new:={H}) r old (mem_insert_of_mem (mem_sdiff.mpr ⟨old,hit⟩)) _ _ gone
        · intro D hd nh; exact (mem_sdiff.mp ((mem_insert.mp hd).resolve_left (by simpa using nh))).1
        · intro D hd; obtain rfl := mem_singleton.mp hd; exact aKept
    · obtain rfl := List.mem_singleton.mp single
      by_cases hit : C∈selected S c H
      · have hp : C\H∈p := mem_image_of_mem _ hit
        exact ⟨_,mem_sdiff.mpr ⟨keepP hp,pFresh hp⟩,Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset,fun eq => (pSmall hit).ne (congrArg Finset.card eq)⟩⟩
      · apply cover_new (raw:=rightSide S c H) (new:=p∪u) r old
          (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨old,hit⟩))) _ _ gone
        · intro D hd nh
          exact (mem_sdiff.mp ((fromB hd).resolve_right (by simpa using nh))).1
        · intro D hd; exact (mem_union.mp hd).elim keepP keepU

theorem reachable_reduced {T ss M} (reach : Reach M (antichain T) ss) : ∀ S∈ss, Reduced S := by
  obtain ⟨i,path⟩ := reach
  induction path with
  | initial => simpa using normalized T
  | pop _ _ ih => exact fun _ h => ih _ (List.mem_cons_of_mem _ h)
  | push _ _ ih =>
    intro S h
    rcases List.mem_cons.mp h with rfl|h
    · exact normalized _
    rcases List.mem_cons.mp h with rfl|h
    · exact normalized _
    exact ih _ (List.mem_cons_of_mem _ h)

end
end ModeCount.SparseInsertions
