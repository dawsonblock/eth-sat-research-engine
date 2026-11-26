import ModeCount.SourceChildOrder

namespace ModeCount.SourceChild
variable {E G P : Type*} [DecidableEq E] [DecidableEq G]

/-- Iterating the row factors in packet.slots order visits precisely the retained
row occurrences of this packet. Columns never contribute positive row choices. -/
def rowOrder (edges : List E) (ea : ∀ e, e ∈ edges) (row col : E → G) (g : G)
    (slots : List (ℕ × E)) (nd : (slots.map Prod.snd).Nodup) (pkt : E → P) (k : P)
    (cover : ∀ e, (∃ slot, (slot,e) ∈ slots) ↔ pkt e=k) :
    let ids := retained edges (Sum.elim row col) g
    let rows := (packetSides ids slots).1.map Prod.snd
    Fin rows.length ≃ {e : {e // row e=g} // pkt e.val=k} := by
  let ids := retained edges (Sum.elim row col) g
  let rows := (packetSides ids slots).1.map Prod.snd
  have nodup : rows.Nodup := by
    change ((slots.filter (fun se => ids.contains (Sum.inl se.2))).map Prod.snd).Nodup
    have h := (List.Nodup.filter (fun e => ids.contains (Sum.inl e)) nd :
      ((slots.map Prod.snd).filter (fun e => ids.contains (Sum.inl e))).Nodup)
    simpa [List.filter_map, Function.comp_def] using h
  have mem (e : E) : e∈rows ↔ row e=g ∧ pkt e=k := by
    simp only [rows,packetSides,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨⟨sl,a⟩,⟨hs,hg⟩,rfl⟩
      exact ⟨(mem_retained edges ea (Sum.elim row col) g (Sum.inl a)).mp (by simpa using hg),
        (cover a).mp ⟨sl,hs⟩⟩
    · rintro ⟨hg,hk⟩
      obtain ⟨sl,hs⟩ := (cover e).mpr hk
      refine ⟨(sl,e), ⟨hs,?_⟩,rfl⟩
      simpa using (mem_retained edges ea (Sum.elim row col) g (Sum.inl e)).mpr hg
  exact (List.Nodup.getEquiv _ nodup).trans {
    toFun := fun e => ⟨⟨e.val,((mem _).mp e.property).1⟩,((mem _).mp e.property).2⟩
    invFun := fun e => ⟨e.val.val,(mem _).mpr ⟨e.val.property,e.property⟩⟩
    left_inv := by intro e; rfl
    right_inv := by intro e; rfl }

end ModeCount.SourceChild
