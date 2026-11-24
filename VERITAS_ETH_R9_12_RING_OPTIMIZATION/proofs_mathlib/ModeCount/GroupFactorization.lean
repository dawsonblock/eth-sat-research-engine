import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ModeCount

open Finset
/-- A local choice selects an exponent tuple for all modes targeting the group.
The substitution factors read the bits of their respective source groups.
This separates every term into independent child contractions, even when
several target modes read the same source assignment. -/
theorem grouped_contraction {R G : Type*} [CommSemiring R] [Fintype G] [DecidableEq G]
    {Bits Choices : G → Type*} [∀ g, Fintype (Bits g)] [∀ g, Fintype (Choices g)]
    (coeff : ∀ g, Bits g → Choices g → R)
    (source : ∀ t s, Choices t → Bits s → R) :
    (∑ x : ∀ g, Bits g, ∏ t, ∑ b : Choices t,
      coeff t (x t) b * ∏ s, source t s b (x s)) =
    ∑ b : ∀ g, Choices g, ∏ s, ∑ y : Bits s,
      coeff s y (b s) * ∏ t, source t s (b t) y := by
  classical
  simp_rw [Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  simp only [prod_mul_distrib]
  rw [prod_comm (f := fun t s => source t s (b t) (x s))]

/-- Number of rows selecting each mode. A tag of value one can represent
the constant term. This counts selected occurrences even for parallel ports. -/
def histogram {Row Tag : Type*} [Fintype Row] [DecidableEq Tag]
    (choice : Row → Tag) (tag : Tag) : ℕ :=
  (univ.filter fun r => choice r = tag).card

/-- Coefficient extraction by counting one term choice per row, exactly as in
the packet entry evaluator. Grouping by the histogram accounts for the
multiplicities when several different row choices give the same monomial. -/
theorem expand_rows {R Row Tag : Type*} [CommSemiring R] [Fintype Row] [DecidableEq Row]
    [Fintype Tag] [DecidableEq Tag] (entry : Row → Tag → R) (value : Tag → R) :
    (∏ r, ∑ z, entry r z * value z) =
    ∑ b ∈ (univ : Finset (Row → Tag)).image histogram,
      (∑ c ∈ univ.filter (fun c : Row → Tag => histogram c = b), ∏ r, entry r (c r)) *
      ∏ z, value z ^ b z := by
  classical
  rw [Fintype.prod_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := histogram) (t := (univ : Finset (Row → Tag)).image histogram)
    (fun c hc => mem_image_of_mem _ hc)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun c hc => ?_
  rw [← (mem_filter.mp hc).2, prod_mul_distrib]
  congr 1
  rw [← Finset.prod_fiberwise' (univ : Finset Row) c value]
  simp [histogram]

/-- The parent product of affine rows contracts as a tuple sum of group
contractions. Each tag may include its packet identifier. A mode with one
source group has factor one at all other source groups. -/
theorem affine_parent_children {R G Row Tag : Type*} [CommSemiring R]
    [Fintype G] [DecidableEq G] [Fintype Row] [DecidableEq Row]
    [Fintype Tag] [DecidableEq Tag] {Bits : G → Type*} [∀ g, Fintype (Bits g)]
    (old : ∀ g, Bits g → R) (row : ∀ g, Bits g → Row → Tag → R)
    (factor : ∀ t s, Tag → Bits s → R) :
    let H := (univ : Finset (Row → Tag)).image histogram
    let coefficient := fun g (y : Bits g) (b : ↥H) => old g y *
      ∑ c ∈ univ.filter (fun c : Row → Tag => histogram c = b.val), ∏ r, row g y r (c r)
    (∑ x : ∀ g, Bits g, ∏ t, old t (x t) *
      ∏ r, ∑ z, row t (x t) r z * ∏ s, factor t s z (x s)) =
    ∑ b : G → ↥H, ∏ s, ∑ y : Bits s,
      coefficient s y (b s) * ∏ t, ∏ z, factor t s z y ^ (b t).val z := by
  classical
  let H := (univ : Finset (Row → Tag)).image histogram
  let coeff := fun g (y : Bits g) (b : ↥H) => old g y *
    ∑ c ∈ univ.filter (fun c : Row → Tag => histogram c = b.val), ∏ r, row g y r (c r)
  let source := fun (_t : G) (s : G) (b : ↥H) (y : Bits s) =>
    ∏ z, factor _t s z y ^ b.val z
  refine Eq.trans ?_ (grouped_contraction (Choices := fun _ => ↥H) coeff source)
  dsimp only [coeff, source]
  refine sum_congr rfl fun x _ => prod_congr rfl fun t _ => ?_
  rw [expand_rows, mul_sum, ← Finset.sum_coe_sort]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_assoc]
  congr 1
  congr 1
  simp_rw [← Finset.prod_pow]
  exact Finset.prod_comm

#print axioms affine_parent_children
#print axioms expand_rows
#print axioms grouped_contraction
end ModeCount
