import ModeCount.SourceChildOrder

namespace ModeCount.SourceChild
variable {E V G : Type*} [DecidableEq E] [DecidableEq G]

/-- Filtering to the chosen group keeps the whole input port tuple of each
inherited vertex. The inverse lookup cannot merge equal-endpoint wires. -/
theorem inherited_incidence (ids : List (E ⊕ E)) (tag : E → E ⊕ E)
    (ports : List E) (members : ∀ e ∈ ports, tag e ∈ ids)
    (e : E ⊕ E) :
    ids.idxOf e ∈ inheritedPorts ids tag ports ↔ ∃ x ∈ ports, tag x=e := by
  simp only [inheritedPorts, List.mem_map]
  exact exists_congr fun x => and_congr_right fun hx =>
    List.idxOf_inj (members x hx)

theorem inherited_nodup (ids : List (E ⊕ E)) (tag : E → E ⊕ E) (inj : Function.Injective tag)
    (ports : List E) (nd : ports.Nodup) (members : ∀ e ∈ ports, tag e ∈ ids) :
    (inheritedPorts ids tag ports).Nodup :=
  nd.map_on fun x hx _ _ h => inj ((List.idxOf_inj (members x hx)).mp h)

/-- Each retained half of every packet slot appears exactly once. The same
parent wire may appear twice, with different row and column child IDs. -/
theorem packet_nodup (ids : List (E ⊕ E)) (slots : List (ℕ × E))
    (nd : (slots.map Prod.snd).Nodup) : (packetPorts ids slots).Nodup := by
  let both : List (E ⊕ E) := (slots.map (Sum.inl ∘ Prod.snd)) ++ (slots.map (Sum.inr ∘ Prod.snd))
  let kept := both.filter ids.contains
  have hboth : both.Nodup := by simpa [both,List.map_map] using both_nodup_aux nd
  have hkept : kept.Nodup := (List.Nodup.filter _ hboth)
  have mem {x : E ⊕ E} (h : x∈kept) : x∈ids := by simpa using (List.mem_filter.mp h).2
  have mapNd := hkept.map_on (f:=ids.idxOf) (fun x hx _ _ eq => (List.idxOf_inj (mem hx)).mp eq)
  simpa [packetPorts,packetSides,kept,both,List.filter_append,List.filter_map,List.map_map,
    Function.comp_def] using mapNd
where
  both_nodup_aux {xs : List E} (h : xs.Nodup) :
      ((xs.map Sum.inl) ++ (xs.map Sum.inr) : List (E ⊕ E)).Nodup := by
    refine List.nodup_append'.mpr ⟨h.map Sum.inl_injective,h.map Sum.inr_injective,?_⟩
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,he⟩ := List.mem_map.mp hy
    cases he

/-- Every port coordinate of the source packet table corresponds to a unique
formal local wire. The equivalence also applies to empty packet vertices. -/
private noncomputable def packetNumber (edges : List E) (ea : ∀ e, e ∈ edges)
    (groups : E ⊕ E → G) (g : G) (slots : List (ℕ × E))
    (pkt : E → P) (k : P)
    (layout : ∀ e, (∃ slot, (slot,e) ∈ slots) ↔ pkt e=k) :
    let ids := retained edges groups g
    {e : {x // groups x=g} // Sum.elim pkt pkt e.val=k} ≃ {n // n ∈ packetPorts ids slots} := by
  let ids := retained edges groups g
  let ports := packetPorts ids slots
  let fiber := {e : {x // groups x=g} // Sum.elim pkt pkt e.val=k}
  have belongs (e : fiber) : e.val.val ∈ ids :=
    (mem_retained edges ea groups g e.val.val).mpr e.val.property
  let number (e : fiber) : {n // n∈ports} := ⟨ids.idxOf e.val.val,
    (packet_incidence ids slots pkt k layout e.val.val (belongs e)).mpr e.property⟩
  have inj : Function.Injective number := by
    intro a b h
    exact Subtype.ext (Subtype.ext ((List.idxOf_inj (belongs a)).mp (congrArg Subtype.val h)))
  have surj : Function.Surjective number := by
    rintro ⟨n,hn⟩
    change n ∈ packetPorts ids slots at hn
    simp only [packetPorts, packetSides,List.mem_append,List.mem_map,List.mem_filter] at hn
    rcases hn with ⟨⟨sl,a⟩,⟨hs,hm⟩,he⟩ | ⟨⟨sl,a⟩,⟨hs,hm⟩,he⟩
    · exact ⟨⟨⟨Sum.inl a, (mem_retained edges ea groups g _).mp (by simpa using hm)⟩,
        (layout a).mp ⟨sl,hs⟩⟩, Subtype.ext he⟩
    · exact ⟨⟨⟨Sum.inr a, (mem_retained edges ea groups g _).mp (by simpa using hm)⟩,
        (layout a).mp ⟨sl,hs⟩⟩, Subtype.ext he⟩
  exact Equiv.ofBijective number ⟨inj,surj⟩

section
variable (edges : List E) (ea : ∀ e, e ∈ edges)
    (groups : E ⊕ E → G) (g : G) (slots : List (ℕ × E))
    (nd : (slots.map Prod.snd).Nodup) (pkt : E → P) (k : P)
    (layout : ∀ e, (∃ slot, (slot,e) ∈ slots) ↔ pkt e=k)

local notation "ids" => retained edges groups g
local notation "coordinates" => packetPorts ids slots

/-- The actual packet tuple's order, on the port type of the formal graph. -/
noncomputable def packetOrder :
    Fin (coordinates).length ≃ {e : {x // groups x=g} // Sum.elim pkt pkt e.val=k} :=
  (List.Nodup.getEquiv _ (packet_nodup ids slots nd)).trans
    (packetNumber edges ea groups g slots pkt k layout).symm

theorem packetOrder_lookup (i : Fin (coordinates).length) :
    (ids).idxOf ((packetOrder edges ea groups g slots nd pkt k layout i).val.val) = (coordinates).get i := by
  let n := packetNumber edges ea groups g slots pkt k layout
  let v := List.Nodup.getEquiv _ (packet_nodup ids slots nd) i
  exact congrArg Subtype.val (n.apply_symm_apply v)

/-- A packet evaluator may consume an arbitrary local table. The complete
ordered input tuple coincides bit for bit for every ambient assignment. -/
theorem packetOrder_read (value : E ⊕ E → Bool) :
    (coordinates).map (readBit ids value) =
      List.ofFn (fun i => value ((packetOrder edges ea groups g slots nd pkt k layout i).val.val)) := by
  conv_lhs => rw [← List.ofFn_get coordinates, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let e := packetOrder edges ea groups g slots nd pkt k layout i
  have mem := (mem_retained edges ea groups g e.val.val).mpr e.val.property
  simp only [Function.comp_apply]
  rw [← packetOrder_lookup edges ea groups g slots nd pkt k layout i]
  change readBit ids value ((ids).idxOf e.val.val) = value e.val.val
  simp [readBit, List.getElem?_idxOf mem]

end
end ModeCount.SourceChild
