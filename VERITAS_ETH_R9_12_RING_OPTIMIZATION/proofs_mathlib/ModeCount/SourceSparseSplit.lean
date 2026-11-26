import ModeCount.SourceCNFNormalize
import Mathlib.Data.Finset.Card

namespace ModeCount.SourceCNF
open Finset
open scoped Classical

abbrev Clause := Finset ℤ
abbrev ClauseSet := Finset Clause

def holds (x : ℕ → Bool) (c : Clause) := ∃ z ∈ c, litHolds x z
def legalSet (S : ClauseSet) := ∀ c ∈ S, ∀ z ∈ c, z ≠ 0
def clean (S : ClauseSet) := S.filter fun c => ¬∃ z ∈ c, -z ∈ c
def antichain (S : ClauseSet) :=
  (clean S).filter fun c => ¬∃ d ∈ clean S, d ≠ c ∧ d ⊆ c

private theorem neg_lit (x : ℕ → Bool) (z : ℤ) (nz : z ≠ 0) :
    litHolds x (-z) ↔ ¬ litHolds x z := by
  unfold litHolds
  rw [Int.natAbs_neg]
  by_cases hp : 0 < z <;> cases x z.natAbs <;> simp [hp] <;> omega

private theorem smaller (S : ClauseSet) (c : Clause) (hc : c ∈ clean S) :
    ∃ d ∈ antichain S, d ⊆ c := by
  have aux (n : ℕ) : ∀ a ∈ clean S, a.card = n → ∃ d ∈ antichain S, d ⊆ a := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha eq
      by_cases small : ∃ d ∈ clean S, d ≠ a ∧ d ⊆ a
      · obtain ⟨d,hd,hne,sub⟩ := small
        have lt : d.card < n := eq ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hne⟩)
        obtain ⟨e,he,es⟩ := ih d.card lt d hd rfl
        exact ⟨e,he,es.trans sub⟩
      · exact ⟨a, mem_filter.mpr ⟨ha,small⟩, Subset.rfl⟩
  exact aux c.card c hc rfl

theorem antichain_correct (S : ClauseSet) (h : legalSet S) (x : ℕ → Bool) :
    setHolds x (antichain S) ↔ setHolds x S := by
  constructor
  · intro model c hc
    by_cases taut : ∃ z ∈ c, -z ∈ c
    · obtain ⟨z,hz,hn⟩ := taut
      by_cases sat : litHolds x z
      · exact ⟨z,hz,sat⟩
      · exact ⟨-z,hn,(neg_lit x z (h c hc z hz)).mpr sat⟩
    · obtain ⟨d,hd,sub⟩ := smaller S c (mem_filter.mpr ⟨hc,taut⟩)
      obtain ⟨z,hz,ok⟩ := model d hd
      exact ⟨z,sub hz,ok⟩
  · intro model c hc
    exact model c (mem_filter.mp (mem_filter.mp hc).1).1

def selected (S : ClauseSet) (k : ℕ) (H : Clause) :=
  S.filter fun c => c.card = k ∧ H ⊆ c

def rightSide (S : ClauseSet) (k : ℕ) (H : Clause) :=
  (S \ selected S k H) ∪ (selected S k H).image (fun c => c \ H) ∪
    H.image (fun z => {-z})

def splitA (S : ClauseSet) (k : ℕ) (H : Clause) :=
  antichain (insert H (S \ selected S k H))

def splitB (S : ClauseSet) (k : ℕ) (H : Clause) := antichain (rightSide S k H)

theorem splitA_iff (S : ClauseSet) (k : ℕ) (H : Clause) (h : legalSet S)
    (hh : ∀ z ∈ H, z ≠ 0) (x : ℕ → Bool) :
    setHolds x (splitA S k H) ↔ setHolds x S ∧ holds x H := by
  have good : legalSet (insert H (S \ selected S k H)) := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hh
    · exact h _ (mem_sdiff.mp hc).1
  rw [splitA,antichain_correct _ good]
  constructor
  · intro a
    have sh := a H (mem_insert_self _ _)
    refine ⟨?_,sh⟩
    intro c hc
    by_cases sel : c ∈ selected S k H
    · obtain ⟨z,hz,ok⟩ := sh
      exact ⟨z,(mem_filter.mp sel).2.2 hz,ok⟩
    · exact a c (mem_insert_of_mem (mem_sdiff.mpr ⟨hc,sel⟩))
  · rintro ⟨s,hx⟩ c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hx
    · exact s _ (mem_sdiff.mp hc).1

theorem splitB_iff (S : ClauseSet) (k : ℕ) (H : Clause) (h : legalSet S)
    (hh : ∀ z ∈ H, z ≠ 0) (x : ℕ → Bool) :
    setHolds x (splitB S k H) ↔ setHolds x S ∧ ¬holds x H := by
  let pick := selected S k H
  have good : legalSet (rightSide S k H) := by
    intro c hc z hz
    rcases mem_union.mp hc with hp | hi
    · rcases mem_union.mp hp with hg | hp
      · exact h _ (mem_sdiff.mp hg).1 z hz
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
        exact h _ (mem_filter.mp hd).1 z (mem_sdiff.mp hz).1
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      have eq := mem_singleton.mp hz
      exact eq ▸ neg_ne_zero.mpr (hh v hv)
  rw [splitB,antichain_correct _ good]
  constructor
  · intro b
    refine ⟨?_,?_⟩
    · intro c hc
      by_cases sel : c ∈ pick
      · have pet : c \ H ∈ rightSide S k H :=
          mem_union_left _ (mem_union_right _ (mem_image_of_mem _ sel))
        obtain ⟨z,hz,ok⟩ := b _ pet
        exact ⟨z,(mem_sdiff.mp hz).1,ok⟩
      · exact b _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hc,sel⟩)))
    · rintro ⟨v,hv,ok⟩
      obtain ⟨z,hz,neg⟩ := b {-v} (mem_union_right _ (mem_image_of_mem _ hv))
      exact (neg_lit x v (hh v hv)).mp ((mem_singleton.mp hz) ▸ neg) ok
  · rintro ⟨s,fail⟩ c hc
    rcases mem_union.mp hc with hp | hi
    · rcases mem_union.mp hp with hg | hp
      · exact s _ (mem_sdiff.mp hg).1
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
        obtain ⟨z,hz,ok⟩ := s d (mem_filter.mp hd).1
        exact ⟨z,mem_sdiff.mpr ⟨hz,fun hm => fail ⟨z,hm,ok⟩⟩,ok⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact ⟨-v,mem_singleton_self _,(neg_lit x v (hh v hv)).mpr (fun sat => fail ⟨v,hv,sat⟩)⟩

noncomputable def modelCount (n : ℕ) (S : ClauseSet) :=
  Nat.card {bits : Fin n → Bool // setHolds (lookup n bits) S}

/-- The two child counts add on the original declared variables, with no
assumption about the correctness of the children's numerical evaluations. -/
theorem split_count (S : ClauseSet) (n k : ℕ) (H : Clause) (h : legalSet S)
    (hh : ∀ z ∈ H, z ≠ 0) :
    modelCount n S = modelCount n (splitA S k H) + modelCount n (splitB S k H) := by
  classical
  let equiv : {x : Fin n → Bool // setHolds (lookup n x) S} ≃
      {x : Fin n → Bool // setHolds (lookup n x) (splitA S k H)} ⊕
      {x : Fin n → Bool // setHolds (lookup n x) (splitB S k H)} :=
    { toFun := fun x => if hc : holds (lookup n x.val) H then
          .inl ⟨x.val,(splitA_iff S k H h hh _).mpr ⟨x.property,hc⟩⟩
        else .inr ⟨x.val,(splitB_iff S k H h hh _).mpr ⟨x.property,hc⟩⟩
      invFun := Sum.elim (fun a => ⟨a.val,((splitA_iff S k H h hh _).mp a.property).1⟩)
        (fun b => ⟨b.val,((splitB_iff S k H h hh _).mp b.property).1⟩)
      left_inv := by
        intro x
        by_cases hc : holds (lookup n x.val) H <;> simp [hc]
      right_inv := by
        intro x
        cases x with
        | inl a => simp [((splitA_iff S k H h hh _).mp a.property).2]
        | inr b => simp [((splitB_iff S k H h hh _).mp b.property).2] }
  rw [modelCount, Nat.card_congr equiv, Nat.card_sum]
  rfl

/-- A completed finite traversal of split nodes. Leaf order is right-first
because the Python list stack appends the two children in the opposite order. -/
inductive SplitTrace : ClauseSet → Type where
  | leaf (S : ClauseSet) : SplitTrace S
  | fork {S : ClauseSet} (k : ℕ) (H : Clause) (valid : legalSet S)
      (core : ∀ z ∈ H, z ≠ 0) (a : SplitTrace (splitA S k H))
      (b : SplitTrace (splitB S k H)) : SplitTrace S

def SplitTrace.leaves {S : ClauseSet} : SplitTrace S → List ClauseSet
  | .leaf S => [S]
  | .fork _ _ _ _ a b => b.leaves ++ a.leaves

theorem leaves_sum (n : ℕ) {S : ClauseSet} (tree : SplitTrace S) :
    (tree.leaves.map (modelCount n)).sum = modelCount n S := by
  induction tree with
  | leaf => simp [SplitTrace.leaves]
  | fork k H valid core a b ia ib =>
    simp [SplitTrace.leaves, ia, ib, split_count _ n k H valid core, Nat.add_comm]

end ModeCount.SourceCNF
