import ModeCount.GroupFactorization

namespace ModeCount
open Finset

section
variable {R G Row Tag : Type*} [CommSemiring R]
  [Fintype G] [DecidableEq G] [Fintype Row] [DecidableEq Row]
  [Fintype Tag] [DecidableEq Tag] {Bits : G → Type*} [∀ g, Fintype (Bits g)]

/-- Exact weighted degree of a row choice, including the zero-weight local tag. -/
theorem histogram_weight (w : Tag → ℕ) (c : Row → Tag) :
    ∑ z, histogram c z * w z = ∑ r, w (c r) := by
  rw [← Finset.sum_fiberwise' (univ : Finset Row) c w]
  simp [histogram]

/-- Coefficient extraction preserves the valuation gained by all selected rows. -/
theorem histogram_coefficient_dvd (base : R) (w : Tag → ℕ) (entry : Row → Tag → R)
    (h : ∀ r z, base^(w z) ∣ entry r z) (b : Tag → ℕ) :
    base^(∑ z, b z * w z) ∣
      ∑ c ∈ univ.filter (fun c : Row → Tag => histogram c = b), ∏ r, entry r (c r) := by
  classical
  apply Finset.dvd_sum
  intro c hc
  rw [← (mem_filter.mp hc).2, histogram_weight, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun r _ => h r (c r)

/-- Finite precision parent-child identity. Each coefficient is explicitly
extracted and each child sums its own bits. The pruning proof uses the total
weight over all targets, including modes with coincident source and target. -/
theorem filtered_parent_children (base : R) (p : ℕ) (hp : base^p = 0) (w : G → Tag → ℕ)
    (old : ∀ g, Bits g → R) (row : ∀ g, Bits g → Row → Tag → R)
    (factor : ∀ t s, Tag → Bits s → R)
    (hrow : ∀ g y r z, base^(w g z) ∣ row g y r z) :
    let H := (univ : Finset (Row → Tag)).image histogram
    let child := fun (b : G → ↥H) s => ∑ y : Bits s, (old s y *
      (∑ c ∈ univ.filter (fun c : Row → Tag => histogram c = (b s).val), ∏ r, row s y r (c r))) *
      ∏ t, ∏ z, factor t s z y ^ (b t).val z
    (∑ x : ∀ g, Bits g, ∏ t, old t (x t) *
      ∏ r, ∑ z, row t (x t) r z * ∏ s, factor t s z (x s)) =
    ∑ b ∈ univ.filter (fun b : G → ↥H => (∑ g, ∑ z, (b g).val z * w g z) < p),
      ∏ s, child b s := by
  classical
  dsimp only
  rw [affine_parent_children]
  symm
  apply Finset.sum_subset (filter_subset _ _)
  intro b _ hb
  have hle : p ≤ ∑ g, ∑ z, (b g).val z * w g z := by simpa using hb
  apply zero_dvd_iff.mp
  rw [← hp]
  apply (pow_dvd_pow base hle).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro g _
  apply Finset.dvd_sum
  intro y _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (histogram_coefficient_dvd base (w g) (row g y) (hrow g y) (b g).val) _) _


#print axioms filtered_parent_children
end
end ModeCount
