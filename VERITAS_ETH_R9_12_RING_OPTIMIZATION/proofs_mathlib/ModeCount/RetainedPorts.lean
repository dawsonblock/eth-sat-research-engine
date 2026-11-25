import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

namespace ModeCount.Packet

/-- The two occurrences of a wire have separate identities in the deformed
point. A group retaining both ends must count both. -/
def portEquiv {W G : Type*} (row col : W → G) (s : G) :
    {e : W ⊕ W // Sum.elim row col e = s} ≃ {e // row e=s} ⊕ {e // col e=s} where
  toFun
    | ⟨.inl e,h⟩ => .inl ⟨e,h⟩
    | ⟨.inr e,h⟩ => .inr ⟨e,h⟩
  invFun
    | .inl ⟨e,h⟩ => ⟨.inl e,h⟩
    | .inr ⟨e,h⟩ => ⟨.inr e,h⟩
  left_inv := by rintro ⟨e,h⟩; cases e <;> rfl
  right_inv := by rintro (⟨e,h⟩|⟨e,h⟩) <;> rfl

theorem port_count {W G : Type*} [Fintype W] [DecidableEq G] (row col : W → G) (s : G) :
    Fintype.card {e : W ⊕ W // Sum.elim row col e = s} =
    (Finset.univ.filter fun e => row e=s).card + (Finset.univ.filter fun e => col e=s).card := by
  rw [Fintype.card_congr (portEquiv row col s),Fintype.card_sum]
  simp [Fintype.card_subtype]

end ModeCount.Packet
