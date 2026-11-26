import ModeCount.DirectedLayout
import Mathlib.Logic.Equiv.Fin.Basic

namespace ModeCount.DirectedLayout.Layout
open Packet Finset

variable {E G : Type*} {q : ℕ} [DecidableEq G] (d : Layout E (Fin q) G)

def packetDigits (k : Fin q) (n : ℕ) : ℕ :=
  if d.pair k false ≠ d.pair k true then n*2^(d.i+1) else 0

private theorem cross_iff (k : Fin q) (v : d.Slots) :
    d.source k v ≠ d.target k v ↔ d.pair k false ≠ d.pair k true := by
  unfold source target
  cases d.orientation v.val <;> simp [ne_comm]

/-- Exact order of Domain.packet_modes for one packet before zero-power filtering.
Inactive packets have no positions. For active ones, exponents form the outer
range and all residues form the inner range, including padded slots. -/
def packetOrder (k : Fin q) (n : ℕ) :
    Fin (d.packetDigits k n) ≃ Σ g, d.Tile g k × Fin n :=
  if h : d.pair k false ≠ d.pair k true then
    ((finCongr (by simp [packetDigits,h])).trans finProdFinEquiv.symm).trans {
      toFun := fun ⟨b,v⟩ => ⟨d.target k v, ⟨v,rfl,(d.cross_iff k v).2 h⟩,b⟩
      invFun := fun ⟨_,v,b⟩ => (b,v.val)
      left_inv := by rintro ⟨b,v⟩; rfl
      right_inv := by rintro ⟨g,⟨v,hg,ne⟩,b⟩; subst g; rfl }
  else
    (finCongr (show d.packetDigits k n = 0 by simp [packetDigits,h])).trans {
      toFun := Fin.elim0
      invFun := fun ⟨g,v,_⟩ => False.elim (h ((d.cross_iff k v.val).1 (by
        rw [v.property.1]; exact v.property.2)))
      left_inv := fun i => i.elim0
      right_inv := by
        rintro ⟨g,⟨v,hg,ne⟩,b⟩; subst g
        exact False.elim (h ((d.cross_iff k v).1 ne)) }

/-- The ordinal of a structured tag gives precisely the source's local digit
b*B+y0. It is independent of the row and column occurrence numbering. -/
theorem packetOrder_index (k : Fin q) (n : ℕ) (g : G) (v : d.Tile g k) (b : Fin n) :
    ((d.packetOrder k n).symm ⟨g,v,b⟩).val = b.val*2^(d.i+1)+v.val.val := by
  obtain ⟨v,hg,ne⟩ := v; subst g
  have active := (d.cross_iff k v).1 ne
  rw [packetOrder, dif_pos active]
  change v.val + 2^(d.i+1) * b.val = b.val * 2^(d.i+1) + v.val
  ac_rfl

end ModeCount.DirectedLayout.Layout
