import ModeCount.ChildSize
import ModeCount.RetainedPorts

namespace ModeCount.Packet
open Finset

/-- The cardinality of the wire type used in constructChild satisfies the
paper bound. Only the packet inventory and its load bound are inputs. -/
theorem child_decreases {Wire Row Col : Type*} [Fintype Wire]
    (graph : TensorGraph Wire Row Col) {a : ℕ} (f : Row → Fin a → Fin 64)
    (g : Col → Fin a → Fin 64) {height packets width : ℕ}
    (load_bound : ∀ γ, load graph univ f g γ ≤ height)
    (inventory : packets*width = height*Fintype.card (Fin a → Fin 64)^2)
    (packing : packets*width ≤ 3*Fintype.card Wire) (active : 0<Fintype.card Wire)
    (i : Fin a) (s : Fin 64) :
    let label := Sum.elim (fun e => f (graph.row e) i) (fun e => g (graph.col e) i)
    let child := Fintype.card {e : Wire ⊕ Wire // label e = s}
    32*child ≤ 3*Fintype.card Wire ∧ child < Fintype.card Wire := by
  dsimp only
  rw [port_count]
  have h := child_edges graph univ f g load_bound inventory (by simpa using packing) i s
  simp only [card_univ] at h
  omega

end ModeCount.Packet
