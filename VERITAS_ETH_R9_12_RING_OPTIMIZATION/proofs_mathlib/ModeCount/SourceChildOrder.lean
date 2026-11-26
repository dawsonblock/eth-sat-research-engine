import ModeCount.SourceChildExpressions
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card

namespace ModeCount.SourceChild

variable {E G : Type*} [DecidableEq E] [DecidableEq G]

private theorem both_nodup (edges : List E) (hn : edges.Nodup) :
    ((edges.map Sum.inl) ++ (edges.map Sum.inr) : List (E ⊕ E)).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨hn.map Sum.inl_injective, hn.map Sum.inr_injective, ?_⟩
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,h⟩ := List.mem_map.mp hy
  cases h

/-- The source's two tagged passes retain each occurrence in a group exactly once. -/
theorem retained_nodup (edges : List E) (hn : edges.Nodup) (groups : E ⊕ E → G) (g : G) :
    (retained edges groups g).Nodup :=
  List.Nodup.filter _ (both_nodup edges hn)

theorem mem_retained (edges : List E) (ha : ∀ e, e ∈ edges) (groups : E ⊕ E → G)
    (g : G) (e : E ⊕ E) : e ∈ retained edges groups g ↔ groups e = g := by
  cases e <;> simp [retained, ha]

/-- Dense wire IDs in enumerate order, with dictionary lookup as the inverse. -/
def wireOrder (edges : List E) (hn : edges.Nodup) (ha : ∀ e, e ∈ edges)
    (groups : E ⊕ E → G) (g : G) :
    Fin (retained edges groups g).length ≃ {e // groups e = g} where
  toFun i := ⟨_, (mem_retained edges ha groups g _).mp (List.get_mem _ i)⟩
  invFun e := ⟨_, List.idxOf_lt_length_iff.mpr ((mem_retained edges ha groups g e.val).mpr e.property)⟩
  left_inv i := Fin.ext ((retained_nodup edges hn groups g).idxOf_getElem i.val i.isLt)
  right_inv e := Subtype.ext (List.idxOf_get _)

theorem dictionary_lookup (edges : List E) (hn : edges.Nodup) (ha : ∀ e, e ∈ edges)
    (groups : E ⊕ E → G) (g : G) (e : {e // groups e=g}) :
    ((wireOrder edges hn ha groups g).symm e).val = (retained edges groups g).idxOf e.val := rfl

/-- Extends a dense order to natural-number indexing. Only indices guaranteed by
the lookup proof are used for tensor entries. -/
def readBit (ids : List (E ⊕ E)) (value : E ⊕ E → Bool) (n : ℕ) : Bool :=
  (ids[n]?.map value).getD false

theorem inherited_read (ids : List (E ⊕ E)) (tag : E → E ⊕ E) (ports : List E)
    (belongs : ∀ e ∈ ports, tag e ∈ ids) (value : E ⊕ E → Bool) :
    (inheritedPorts ids tag ports).map (readBit ids value) = ports.map (value ∘ tag) := by
  rw [inheritedPorts, List.map_map]
  apply List.map_congr_left
  intro e he
  simp [Function.comp_def, readBit, List.getElem?_idxOf (belongs e he)]

/-- Slot labels do not become wire IDs. Row bits precede column bits, and
each block retains the supplied packet slot order. Empty packets give []. -/
theorem packet_read (ids : List (E ⊕ E)) (slots : List (ℕ × E)) (value : E ⊕ E → Bool) :
    let (rs,cs) := packetSides ids slots
    (packetPorts ids slots).map (readBit ids value) =
      rs.map (fun se => value (.inl se.2)) ++ cs.map (fun se => value (.inr se.2)) := by
  simp only [packetPorts, packetSides, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro se hs
  · have mem : Sum.inl se.2 ∈ ids := by simpa using (List.mem_filter.mp hs).2
    simp [Function.comp_def,readBit,List.getElem?_idxOf mem]
  · have mem : Sum.inr se.2 ∈ ids := by simpa using (List.mem_filter.mp hs).2
    simp [Function.comp_def,readBit,List.getElem?_idxOf mem]

/-- The generated array contains precisely the incidences of this packet.
A validated layout lists each of its parent occurrences at a unique slot. -/
theorem packet_incidence (ids : List (E ⊕ E)) (slots : List (ℕ × E)) (pkt : E → P) (k : P)
    (layout : ∀ e, (∃ slot, (slot,e) ∈ slots) ↔ pkt e=k) (e : E ⊕ E) (he : e ∈ ids) :
    ids.idxOf e ∈ packetPorts ids slots ↔ Sum.elim pkt pkt e = k := by
  have eqn (a : E ⊕ E) : ids.idxOf e = ids.idxOf a ↔ e=a := List.idxOf_inj he
  simp only [packetPorts, packetSides, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨⟨slot,a⟩,⟨hs,_⟩,hi⟩ | ⟨⟨slot,a⟩,⟨hs,_⟩,hi⟩)
    · have eq := (eqn (.inl a)).mp hi.symm
      subst e
      exact (layout a).mp ⟨slot,hs⟩
    · have eq := (eqn (.inr a)).mp hi.symm
      subst e
      exact (layout a).mp ⟨slot,hs⟩
  · intro h
    cases e with
    | inl a =>
      obtain ⟨slot,hs⟩ := (layout a).mpr h
      exact Or.inl ⟨(slot,a),⟨hs, by simpa using he⟩,rfl⟩
    | inr a =>
      obtain ⟨slot,hs⟩ := (layout a).mpr h
      exact Or.inr ⟨(slot,a),⟨hs, by simpa using he⟩,rfl⟩

end ModeCount.SourceChild
