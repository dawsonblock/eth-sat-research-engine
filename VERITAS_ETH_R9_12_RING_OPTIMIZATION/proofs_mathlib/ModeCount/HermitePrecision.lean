import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring

namespace ModeCount.Hermite
open Finset

/-- Weight of jet j through order m, including the reciprocal-series coefficients. -/
noncomputable def weight {K : Type*} [Field K] (outer x : K) (c : ℕ → K) (m j : ℕ) : K :=
  outer * ∑ r ∈ range (m+1-j), c r * x^(r+j)

/-- Clear all denominators in the complete jet simultaneously. The subring
can be the rationals integral at 2. The hypotheses express integrality of
the reciprocal, the normalized outer factor, and the normalized evaluation point. -/
theorem clear_weights {K : Type*} [Field K] (S : Subring K) {outer x : K}
    {A d m : ℕ} {c : ℕ → K} (hout : (2:K)^A * outer ∈ S)
    (hx : (2:K)^d * x ∈ S) (hc : ∀ r, c r ∈ S) (j : ℕ) :
    (2:K)^(A+m*d) * weight outer x c m j ∈ S := by
  unfold weight
  rw [Finset.mul_sum, Finset.mul_sum]
  apply S.sum_mem
  intro r hr
  have hle : r+j ≤ m := by have := mem_range.mp hr; omega
  let slack := m-(r+j)
  have hpow : A+m*d = A + d*(r+j) + d*slack := by
    have he : r+j+slack = m := by dsimp [slack]; omega
    calc A+m*d = A+(r+j+slack)*d := by rw [he]
         _ = _ := by ring
  rw [hpow, pow_add, pow_add]
  convert S.mul_mem (S.mul_mem (S.mul_mem hout (hc r)) (S.pow_mem hx (r+j)))
    (S.pow_mem (show (2:K) ∈ S by simpa using S.natCast_mem 2) (d*slack)) using 1 <;>
    simp only [mul_pow, ← pow_mul] <;> ring

/-- For the highest Taylor coefficient no reciprocal-series cancellation is possible. -/
theorem last_weight {K : Type*} [Field K] (outer x : K) {c : ℕ → K} (hc : c 0 = 1) (m : ℕ) :
    weight outer x c m m = outer*x^m := by simp [weight, hc]

/-- Independent lift errors at different precisions give a single error in
2^p S after summation. The weights and errors may vary freely with the index. -/
theorem sum_lift_errors {K I : Type*} [Field K] (S : Subring K) (indices : Finset I)
    (p : ℕ) (loss : I → ℕ) (w actual lifted : I → K)
    (hw : ∀ j ∈ indices, (2:K)^(loss j)*w j ∈ S)
    (he : ∀ j ∈ indices, ∃ e ∈ S, lifted j - actual j = (2:K)^(p+loss j)*e) :
    ∃ e ∈ S, (∑ j ∈ indices, w j * lifted j) - (∑ j ∈ indices, w j * actual j) =
      (2:K)^p*e := by
  classical
  choose err herr heq using fun (j : ↥indices) => he j j.property
  refine ⟨∑ j : ↥indices, ((2:K)^(loss j.val)*w j.val)*err j,
    S.sum_mem (fun j _ => S.mul_mem (hw j.val j.property) (herr j)), ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, heq j, pow_add]
  ring

#print axioms sum_lift_errors
#print axioms clear_weights
#print axioms last_weight
end ModeCount.Hermite
