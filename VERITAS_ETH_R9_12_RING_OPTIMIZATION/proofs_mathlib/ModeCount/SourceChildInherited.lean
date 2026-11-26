import ModeCount.FrozenGraph
import ModeCount.SourceChildOrder

namespace ModeCount.SourceChild
open Creation Packet RawLayout Hermite
open scoped Polynomial

/-- Interpret a source vertex callback at the ports in its stored tuple order. -/
def orderedParent {E V Q R : Type*} (row : E → V) (col : E → Q)
    (rp : ∀ v, List {e // row e=v}) (cp : ∀ v, List {e // col e=v})
    (rt : V → List Bool → R) (ct : Q → List Bool → R) : ChildNetwork E V Q R where
  vertex := row
  packet := col
  oldEntry v bits := rt v ((rp v).map bits)
  packetEntry v bits := ct v ((cp v).map bits)

section
variable {E V Q G : Type*} [DecidableEq E] [DecidableEq G]
    {F : twoIntegral[X]} {ell : ℕ} (row : E → V) (col : E → Q)
    (rp : ∀ v, List {e // row e=v}) (cp : ∀ v, List {e // col e=v})
    (rt : V → List Bool → RingUV F ell) (ct : Q → List Bool → RingUV F ell)
    (groups : V ⊕ Q → G) (edges : List E) (ea : ∀ e, e ∈ edges)
local notation "H" => orderedParent row col rp cp rt ct
local notation "grp" => label (rowGroup H groups) (columnGroup H groups)
include ea

/-- Row vertex copied into the child. Port permutations are allowed because
the source indexes the original tuple, never the sorted edge list. -/
theorem copied_row_entry (r : V) (g : G) (keep : groups (.inl r)=g) (value : E ⊕ E → Bool) :
    let ids := retained edges grp g
    rt r ((inheritedPorts ids Sum.inl ((rp r).map Subtype.val)).map (readBit ids value)) =
    groupedEntry H groups g ⟨.inl r, keep⟩ (fun b => value b.val.val) := by
  dsimp only
  rw [inherited_read]
  · simp only [groupedEntry,orderedParent,List.map_map,Function.comp_def]
  · intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    apply (mem_retained edges ea grp g _).mpr
    change groups (.inl (row a.val)) = g
    rw [a.property,keep]

/-- A column inherited as an old (row-side) child vertex uses the parent's
column wire identities and original input port order. -/
theorem copied_column_entry (c : Q) (g : G) (keep : groups (.inr c)=g) (value : E ⊕ E → Bool) :
    let ids := retained edges grp g
    ct c ((inheritedPorts ids Sum.inr ((cp c).map Subtype.val)).map (readBit ids value)) =
    groupedEntry H groups g ⟨.inr c, keep⟩ (fun b => value b.val.val) := by
  dsimp only
  rw [inherited_read]
  · simp only [groupedEntry,orderedParent,List.map_map,Function.comp_def]
  · intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    apply (mem_retained edges ea grp g _).mpr
    change groups (.inr (col a.val)) = g
    rw [a.property,keep]

end
end ModeCount.SourceChild
