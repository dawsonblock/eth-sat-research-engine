import ModeCount.FilteredChildren

namespace ModeCount
open Finset

/-- An occurrence can be a tagged row or column half of an old wire. This
bijection gives the actual wires of the child from their group label. -/
def groupBits {E G : Type*} (label : E → G) :
    (E → Bool) ≃ (∀ g, {e // label e = g} → Bool) where
  toFun x _ e := x e.val
  invFun y e := y (label e) ⟨e,rfl⟩
  left_inv _ := rfl
  right_inv y := by funext g ⟨e, h⟩; subst g; rfl

/-- Each old tensor depends only on its group's retained wires. Each new packet
tensor multiplies its target coefficient by its source monomials. Summing
over the child's retained wires contracts precisely these tensors. -/
theorem packet_children {R E G P : Type*} [CommSemiring R] [Fintype E] [DecidableEq E] [Fintype G]
    [DecidableEq G] [Fintype P] [DecidableEq P] (label : E → G)
    {Choice : G → P → Type*} [∀ g k, Fintype (Choice g k)]
    (old : ∀ g, ({e // label e = g} → Bool) → R)
    (coeff : ∀ g k, ({e // label e = g} → Bool) → Choice g k → R)
    (source : ∀ t s k, Choice t k → ({e // label e = s} → Bool) → R) :
    (∑ x : E → Bool, ∏ g, old g (groupBits label x g) * ∏ k,
      ∑ b : Choice g k, coeff g k (groupBits label x g) b * ∏ s, source g s k b (groupBits label x s)) =
    ∑ b : ∀ g k, Choice g k, ∏ s, ∑ y : {e // label e = s} → Bool, old s y *
      ∏ k, (coeff s k y (b s k) * ∏ t, source t s k (b t k) y) := by
  classical
  let cc := fun g y (b : ∀ k, Choice g k) => old g y * ∏ k, coeff g k y (b k)
  let ss := fun t s (b : ∀ k, Choice t k) y => ∏ k, source t s k (b k) y
  trans ∑ b : ∀ g k, Choice g k, ∏ s, ∑ y, cc s y (b s) * ∏ t, ss t s (b t) y
  · rw [← grouped_contraction cc ss]
    refine Fintype.sum_equiv (groupBits label) _ _ fun x => ?_
    refine prod_congr rfl fun g _ => ?_
    dsimp [cc, ss]
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [prod_mul_distrib, mul_assoc, prod_comm (f := fun k s => source g s k (b k) (groupBits label x s))]
  · refine sum_congr rfl fun b _ => prod_congr rfl fun s _ => sum_congr rfl fun y _ => ?_
    dsimp [ss, cc]
    rw [prod_mul_distrib, mul_assoc, prod_comm (f := fun t k => source t s k (b t k) y)]

#print axioms packet_children
end ModeCount
