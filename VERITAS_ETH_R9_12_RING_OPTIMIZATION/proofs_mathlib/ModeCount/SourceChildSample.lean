import ModeCount.SourceChildRows
import ModeCount.SourceChildAssignment
import ModeCount.SourceChildContraction
import ModeCount.SourceEntryChannels
import ModeCount.SourceEntry
import ModeCount.OrderedPoint

namespace ModeCount.SourceChild
open DirectedLayout RawLayout Packet Finset Normalized Deformation
open scoped Classical

section
variable {E V A : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [CommRing A] {q r : ℕ} (d : Layout E (Fin q) (Fin r))
    (groups : V → Fin r) (edges : List E) (en : edges.Nodup) (ea : ∀ e, e∈edges)
    (vertices : List V) (vn : vertices.Nodup) (va : ∀ v, v∈vertices)
    (slots : Fin q → List (ℕ × E)) (nd : ∀ k, ((slots k).map Prod.snd).Nodup)
    (cover : ∀ k e, (∃ sl, (sl,e)∈slots k) ↔ d.packet e=k)
local notation "grp" => label d.row d.col
variable (vertex : ∀ g, {e // label d.row d.col e=g} → {v // groups v=g})
    (vp : ∀ g v, List {e // vertex g e=v}) (tensor : V → List Bool → A)

private def old (g) (v : {v // groups v=g}) (bits : {e // vertex g e=v} → Bool) : A :=
  tensor v.val ((vp g v).map bits)

private noncomputable def factors (S : Finset ℤ) (K p w : ℕ) (t : ℤ) (z invOdd : A)
    (g : Fin r) (k : Fin q) (y : CellBits d.row d.col d.packet g k) (row : Cell d.row d.packet g k) :
    Option (d.Tile g k × Fin (p-w)) → A :=
  let localSum := ∑ c : d.Near g k, value S K t ((d.slot c.val.val:ℤ)-d.slot row.val.val) z invOdd *
    bit (y ⟨⟨.inr c.val.val,d.near_group row c⟩,c.val.property⟩)
  rowTerm S K d.i p w t z invOdd (d.delta g k row) (cellRow d.row d.col d.packet g k row y) localSum

private noncomputable def forms (p w : ℕ) (g : Fin r) (k : Fin q) (tag : d.Tile g k × Fin (p-w))
    (y : CellBits d.row d.col d.packet (d.source k tag.1.val) k) : A :=
  ∑ c : d.Far g k tag.1, (d.index g k tag.1 c:A)^tag.2.val *
    bit (y ⟨⟨.inr c.val.val,(d.owner_address k c.val).symm.trans
      (congrArg (d.source k) (d.far_address c))⟩,c.val.property⟩)

private abbrev Beta (p w : ℕ) := Tuple (Cell d.row d.packet) (fun g k => d.Tile g k × Fin (p-w)) p

noncomputable def assembledValue (S : Finset ℤ) (K p w : ℕ) (t : ℤ) (z invOdd : A)
    (b : Beta d p w) (g : Fin r) : A :=
  let ids := retained edges grp g
  let vnum := vertexOrder vertices vn va groups g
  ∑ bits : Fin ids.length → Bool,
    (∏ j, tensor (vnum j).val (((vp g (vnum j)).map (fun e => ids.idxOf e.val.val)).map (denseRead bits))) *
    ∏ k, SourceEntry.packetValue grp (halfPacket d.packet) (factors d S K p w t z invOdd)
      (fun _ k tag => d.source k tag.1.val) (forms d p w) b g k
      (decodeTuple (packetOrder edges ea grp g (slots k) (nd k) d.packet k (cover k))
        ((packetPorts ids (slots k)).map (denseRead bits)))
      (rowOrder edges ea d.row d.col g (slots k) (nd k) d.packet k (cover k))
      (d.packetOrder k (p-w))

include en in
theorem assembledValue_eq (S : Finset ℤ) (K p w : ℕ) (t : ℤ) (z invOdd : A)
    (b : Beta d p w) (g : Fin r) :
    assembledValue d groups edges ea vertices vn va slots nd cover vertex vp tensor S K p w t z invOdd b g =
      (d.paddedChild vertex (old d groups vertex vp tensor) S K p w t z invOdd b g).contract := by
  let ids := retained edges grp g
  let wire := wireOrder edges en ea grp g
  let assign := wire.arrowCongr (Equiv.refl Bool)
  let vnum := vertexOrder vertices vn va groups g
  unfold assembledValue ChildNetwork.contract
  apply Fintype.sum_equiv assign
  intro bits
  let val := extendBits ids bits
  have ix : readBit ids val = denseRead bits := read_dense _ (retained_nodup edges en grp g) _
  have read (e : {x // grp x=g}) : denseRead bits (ids.idxOf e.val) = assign bits e := by
    unfold denseRead
    rw [dite_eq_left (List.idxOf_lt_length_iff.mpr ((mem_retained edges ea grp g e.val).mpr e.property))]
    rfl
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv vnum
    intro j
    change tensor (vnum j).val (((vp g (vnum j)).map _).map (denseRead bits)) =
      tensor (vnum j).val ((vp g (vnum j)).map _)
    rw [List.map_map]
    apply congrArg (tensor _)
    apply List.map_congr_left
    intro e _
    exact read e.val
  · apply prod_congr rfl
    intro k _
    rw [← ix]
    erw [decode_packet edges ea grp g (slots k) (nd k) d.packet k (cover k) val]
    have eq : (fun e : {e : {x // grp x=g} // halfPacket d.packet e.val=k} => val e.val.val) =
        partitionBits (fun e : {x // grp x=g} => halfPacket d.packet e.val) k (assign bits) :=
      funext fun e => read e.val
    erw [eq]
    exact SourceEntry.packetValue_eq grp (halfPacket d.packet) vertex (old d groups vertex vp tensor)
      (factors d S K p w t z invOdd) (fun _ k tag => d.source k tag.1.val) (forms d p w)
      b g k _ _ _

include en in
/-- Fully specified per-point sum with dense child IDs and ordered port arrays,
actual fixed-packet channel order, positive-target filtering and all groups. -/
theorem assembled_point {a : ℕ} (hi : d.i<a) (within : ∀ e, d.slot e<2^a) (j : ℤ)
    (p w : ℕ) (hw : 0<w) (bound : w≤a+1-d.i) (nilpotent : (2:A)^p=0) (z invOdd : A) :
    let S := Ico (-(2:ℤ)^a) (2^a)
    let t := 2^d.i*(2*j+1)
    Layout.accumulate (fun pos g =>
      assembledValue d groups edges ea vertices vn va slots nd cover vertex vp tensor
        S (a+1) p w t z invOdd ((d.positions p w hw).symm pos).val g) =
      rawPoint d.row d.col d.packet d.slot (oldProduct grp vertex (old d groups vertex vp tensor))
        S (a+1) t z invOdd := by
  dsimp only
  simp_rw [assembledValue_eq d groups edges en ea vertices vn va slots nd cover vertex vp tensor]
  exact d.ordered_point vertex (old d groups vertex vp tensor) hi within j p w hw bound nilpotent z invOdd

end
#print axioms assembled_point
end ModeCount.SourceChild
