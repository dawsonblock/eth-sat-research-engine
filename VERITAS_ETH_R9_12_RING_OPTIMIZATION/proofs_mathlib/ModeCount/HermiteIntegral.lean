import ModeCount.HermiteCRT

namespace ModeCount.Hermite
open Finset Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

/-- Scaling about t turns each normalized factor into 1 + α/(t-v) X. -/
theorem scaled_outer (s : Finset K) (q : K → ℕ) (t α : K) :
    (outer s q t).comp (C α * X + C t) =
    ∏ v ∈ s.erase t, (1 + C (α/(t-v))*X)^q v := by
  classical
  unfold outer
  simp only [mul_comp, C_comp, eval_prod, modulus, eval_pow, eval_sub, eval_X, eval_C,
    Polynomial.prod_comp, pow_comp, sub_comp, X_comp, C_comp, ← Finset.prod_inv_distrib]
  simp_rw [← inv_pow, map_prod, map_pow]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun v hv => ?_
  rw [← mul_pow]
  congr 1
  have hn : t-v ≠ 0 := sub_ne_zero.mpr (ne_of_mem_erase hv).symm
  have he : C (t-v)⁻¹ * C (t-v) = (1:K[X]) := by rw [← C_mul, inv_mul_cancel₀ hn, C_1]
  rw [div_eq_mul_inv, C_mul]
  rw [map_sub] at he
  linear_combination (norm := ring_nf) he

/-- Both the scaled outer and its finite reciprocal have polynomial lifts over S.
For the dyadic grid one takes S to be the rationals integral at 2. -/
theorem reciprocal_over_subring (S : Subring K) (s : Finset K) (q : K → ℕ) (t α : K)
    (h : ∀ v ∈ s.erase t, α/(t-v) ∈ S) :
    ∃ e r : S[X],
      e.map S.subtype = (outer s q t).comp (C α * X + C t) ∧
      r.map S.subtype = inverseJet ((outer s q t).comp (C α * X + C t)) (q t) := by
  classical
  let e : S[X] := ∏ v ∈ (s.erase t).attach,
    (1 + C (⟨α/(t-v.val), h v.val v.property⟩ : S)*X)^q v.val
  have he : e.map S.subtype = (outer s q t).comp (C α * X + C t) := by
    rw [scaled_outer]
    simp [e, Polynomial.map_prod]
    exact Finset.prod_attach _ (fun v => (1 + C (α/(t-v))*X)^q v)
  refine ⟨e, ∑ j ∈ range (q t), (1-e)^j, he, ?_⟩
  simp [inverseJet, Polynomial.map_sum, he]

#print axioms scaled_outer
#print axioms reciprocal_over_subring
end ModeCount.Hermite
