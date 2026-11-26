import ModeCount.SourceChildOrder
import ModeCount.LeafLoop
import ModeCount.RawLayout

namespace ModeCount.SourceChild
open Packet Finset

/-- Pull both endpoints and both local tensors back along wire and vertex
numberings. The packet type is preserved, so even zero-arity packets remain. -/
def reindex {E V P E' V' R : Type*} (H : ChildNetwork E V P R)
    (wire : E' ≃ E) (vertex : V' ≃ V) : ChildNetwork E' V' P R where
  vertex e := vertex.symm (H.vertex (wire e))
  packet e := H.packet (wire e)
  oldEntry v b := H.oldEntry (vertex v) fun e => b ⟨wire.symm e.val, by simp [e.property]⟩
  packetEntry k b := H.packetEntry k fun e => b ⟨wire.symm e.val, by simp [e.property]⟩

/-- Changing all array wire IDs and inherited vertex IDs by bijections
preserves the full sum over assignments, for every tensor entry function. -/
theorem reindex_contract {E V P E' V' R : Type*} [CommSemiring R]
    [Fintype E] [Fintype V] [Fintype P] [Fintype E'] [Fintype V']
    [DecidableEq E] [DecidableEq E'] (H : ChildNetwork E V P R)
    (wire : E' ≃ E) (vertex : V' ≃ V) :
    (reindex H wire vertex).contract = H.contract := by
  let bits := wire.arrowCongr (Equiv.refl Bool)
  unfold ChildNetwork.contract
  apply Fintype.sum_equiv bits
  intro b
  change (∏ v, H.oldEntry (vertex v) (partitionBits H.vertex (vertex v) (bits b))) *
      ∏ k, H.packetEntry k (partitionBits H.packet k (bits b)) = _
  rw [vertex.prod_comp (fun v => H.oldEntry v (partitionBits H.vertex v (bits b)))]

variable {E V G : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq G]

/-- The source allocates consecutive row identities by filtering the parent
vertex tuple, preserving its order even when it differs from label sorting. -/
def vertexOrder (vs : List V) (hn : vs.Nodup) (ha : ∀ v, v ∈ vs) (groupOf : V → G) (g : G) :
    Fin (inheritedVertices vs groupOf g).length ≃ {v // groupOf v = g} :=
  (List.Nodup.getEquiv _ (List.Nodup.filter _ hn)).trans
    (Equiv.subtypeEquivRight fun v => by simp [inheritedVertices, ha])

/-- Contraction of the child indexed by the source's enumerate/dictionary
wire IDs, its sequential row IDs, and its original packet IDs. -/
theorem numbered_child_contract {R : Type*} [CommSemiring R] {q : ℕ} [Fintype E] [Fintype V]
    (edges : List E) (en : edges.Nodup) (ea : ∀ e, e ∈ edges)
    (vertices : List V) (vn : vertices.Nodup) (va : ∀ v, v ∈ vertices)
    (ends : E ⊕ E → V) (groupOf : V → G) (g : G)
    (H : ChildNetwork {e // groupOf (ends e) = g} {v // groupOf v = g} (Fin q) R) :
    (reindex H (wireOrder edges en ea (groupOf ∘ ends) g)
        (vertexOrder vertices vn va groupOf g)).contract = H.contract :=
  reindex_contract H _ _

end ModeCount.SourceChild
