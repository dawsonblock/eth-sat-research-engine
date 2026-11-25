import ModeCount.ConstructedChild
import ModeCount.PacketAddress

namespace ModeCount.LeafLoop
open Packet
variable {R : Type*} [CommSemiring R]

def vertexLoop : (n : ℕ) → (Fin n → R) → R
  | 0,_ => 1
  | n+1,f => vertexLoop n (fun i => f i.castSucc) * f (Fin.last n)

def assignmentLoop : (n : ℕ) → (Fin n → R) → R
  | 0,_ => 0
  | n+1,f => assignmentLoop n (fun i => f i.castSucc) + f (Fin.last n)

private theorem vertices (n : ℕ) (f : Fin n → R) : vertexLoop n f = ∏ i, f i := by
  induction n with
  | zero => simp [vertexLoop]
  | succ n ih => rw [vertexLoop, ih, Fin.prod_univ_castSucc]

private theorem assignments (n : ℕ) (f : Fin n → R) : assignmentLoop n f = ∑ i, f i := by
  induction n with
  | zero => simp [assignmentLoop]
  | succ n ih => rw [assignmentLoop, ih, Fin.sum_univ_castSucc]

variable {E V Q : Type*} [Fintype E] [Fintype V] [Fintype Q]
variable (H : ChildNetwork E V Q R) (wire : E ≃ Fin (Fintype.card E))
variable (vertex : Fin (Fintype.card (V ⊕ Q)) ≃ (V ⊕ Q))

def entry (bits : E → Bool) : V ⊕ Q → R :=
  Sum.elim (fun v => H.oldEntry v (partitionBits H.vertex v bits))
    (fun q => H.packetEntry q (partitionBits H.packet q bits))

def run : R :=
  assignmentLoop (2^Fintype.card E) fun word =>
    vertexLoop (Fintype.card (V ⊕ Q)) fun i =>
      entry H (fun e => word.val.testBit (wire e).val) (vertex i)

/-- Covers parallel wires, empty graphs and zero-arity vertices in any order. -/
theorem run_eq [DecidableEq E] : run H wire vertex = H.contract := by
  classical
  rw [run, assignments]
  let bits := (PacketAddress.bits (Fintype.card E)).trans
    (wire.symm.arrowCongr (Equiv.refl Bool))
  apply Fintype.sum_equiv bits
  intro word
  rw [vertices]
  change (∏ i, entry H (bits word) (vertex i)) = _
  rw [vertex.prod_comp, Fintype.prod_sum_type]
  rfl

end ModeCount.LeafLoop
