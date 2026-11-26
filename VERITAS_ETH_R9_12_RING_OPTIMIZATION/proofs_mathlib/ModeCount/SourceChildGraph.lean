import ModeCount.SourceChildAssignment
import ModeCount.SourceChildInherited
import ModeCount.SourceChildContraction
import ModeCount.SourceEntry

set_option Elab.async false

namespace ModeCount.SourceChild
open Creation Packet RawLayout Hermite Finset
open scoped Polynomial

noncomputable section
variable {E V Q G : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]
    {F : twoIntegral[X]} {ell q : ℕ} (row : E → V) (col : E → Q)
    (rp : ∀ v, List {e // row e=v}) (cp : ∀ v, List {e // col e=v})
    (rt : V → List Bool → RingUV F ell) (ct : Q → List Bool → RingUV F ell)
    (groups : V ⊕ Q → G) (edges : List E) (en : edges.Nodup) (ea : ∀ e, e ∈ edges)
    (vertices : List (V ⊕ Q)) (vn : vertices.Nodup) (va : ∀ v, v ∈ vertices)
    (pkt : E → Fin q) (slots : Fin q → List (ℕ × E))
    (slotNd : ∀ k, ((slots k).map Prod.snd).Nodup)
    (slotCover : ∀ k e, (∃ slot, (slot,e) ∈ slots k) ↔ pkt e=k)
local notation "H" => orderedParent row col rp cp rt ct
local notation "grp" => label (rowGroup H groups) (columnGroup H groups)
local notation "childVertex" => groupedVertex H groups
local notation "childOld" => groupedEntry H groups

variable {Rows Tags : G → Fin q → Type*}
    [∀ s k, Fintype (Rows s k)] [∀ s k, DecidableEq (Rows s k)]
    [∀ s k, Fintype (Tags s k)] [∀ s k, DecidableEq (Tags s k)]
    (entries : ∀ s k, ({e : {x // Sum.elim (fun e => groups (.inl (row e))) (fun e => groups (.inr (col e))) x=s} // halfPacket pkt e.val=k} → Bool) →
      Rows s k → Option (Tags s k) → RingUV F ell)
    (owner : ∀ s k, Tags s k → G)
    (forms : ∀ s k z, ({e : {x // Sum.elim (fun e => groups (.inl (row e))) (fun e => groups (.inr (col e))) x=owner s k z} // halfPacket pkt e.val=k} → Bool) → RingUV F ell)
    {p : ℕ} (b : Tuple Rows Tags p) (g : G)
    {n h : Fin q → ℕ} (rows : ∀ k, Fin (n k) ≃ Rows g k)
    (allTags : ∀ k, Fin (h k) ≃ Σ s, Tags s k)

local notation "ids" => retained edges grp g
local notation "wire" => wireOrder edges en ea grp g
local notation "oldOrder" => vertexOrder vertices vn va groups g
local notation "ports" => fun k => packetOrder edges ea grp g (slots k) (slotNd k) pkt k (slotCover k)

private def oldAt (read : ℕ → Bool) (v : V ⊕ Q) : RingUV F ell :=
  match v with
  | .inl r => rt r ((inheritedPorts ids Sum.inl ((rp r).map Subtype.val)).map read)
  | .inr c => ct c ((inheritedPorts ids Sum.inr ((cp c).map Subtype.val)).map read)

include en in
/-- Source evaluation reads each inherited vertex at its own listed ports,
then each padded packet's row/column array, using the dense child assignment.
The packet's numerical product is computed from row factors and source forms. -/
theorem assembled_child_contract :
    (∑ bits : Fin (ids).length → Bool,
      (∏ j, oldAt row col rp cp rt ct groups edges g (denseRead bits) (oldOrder j).val) *
      ∏ k, SourceEntry.packetValue grp (halfPacket pkt) entries owner forms b g k
        (decodeTuple (ports k) ((packetPorts ids (slots k)).map (denseRead bits))) (rows k) (allTags k)) =
    (constructChild grp (halfPacket pkt) childVertex childOld entries owner forms p b g).contract := by
  let assign := (wire).arrowCongr (Equiv.refl Bool)
  unfold ChildNetwork.contract
  apply Fintype.sum_equiv assign
  intro bits
  let value := extendBits ids bits
  have indexing : readBit ids value = denseRead bits := read_dense _ (retained_nodup edges en grp g) _
  have decoded (e : {x // grp x=g}) : value e.val = assign bits e := by
    unfold value extendBits denseRead
    rw [dite_eq_left (List.idxOf_lt_length_iff.mpr ((mem_retained edges ea grp g e.val).mpr e.property))]
    rfl
  rw [←indexing]
  apply congrArg₂ (· * ·)
  · rw [(oldOrder).prod_comp (fun v => oldAt row col rp cp rt ct groups edges g (readBit ids value) v.val)]
    apply prod_congr rfl
    rintro ⟨v,keep⟩ _
    change oldAt row col rp cp rt ct groups edges g (readBit ids value) v =
      groupedEntry H groups g ⟨v,keep⟩ (fun e => assign bits e.val)
    have eq : (fun e : {e // groupedVertex H groups g e=⟨v,keep⟩} => value e.val.val) =
        (fun e => assign bits e.val) := funext fun i => decoded i.val
    rw [←eq]
    cases v with
    | inl r => exact copied_row_entry row col rp cp rt ct groups edges ea r g keep value
    | inr c => exact copied_column_entry row col rp cp rt ct groups edges ea c g keep value
  · apply prod_congr rfl
    intro k _
    erw [decode_packet edges ea grp g (slots k) (slotNd k) pkt k (slotCover k) value]
    have eq : (fun e : {e : {x // grp x=g} // halfPacket pkt e.val=k} => value e.val.val) =
        partitionBits (fun e : {x // grp x=g} => halfPacket pkt e.val) k (assign bits) :=
      funext fun i => decoded i.val
    erw [eq]
    exact SourceEntry.packetValue_eq grp (halfPacket pkt) childVertex childOld entries owner forms
      b g k _ (rows k) (allTags k)

#print axioms assembled_child_contract
end
end ModeCount.SourceChild
