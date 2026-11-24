import ModeCount.HermiteIntegral
import ModeCount.HermitePrecision
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace ModeCount.Hermite
open Polynomial Finset

/-- The lift domain for the scalar Hermite weights. Mathlib sets v₂(0)=0. -/
def twoIntegral : Subring ℚ where
  carrier := {x | 0 ≤ padicValRat 2 x}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change 0 ≤ padicValRat 2 (a+b)
    by_cases hab : a+b=0
    · simp [hab]
    · exact (le_min ha hb).trans (padicValRat.min_le_padicValRat_add hab)
  mul_mem' := by
    intro a b ha hb
    change 0 ≤ padicValRat 2 (a*b)
    by_cases h : a*b=0
    · simp [h]
    · obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp h
      rw [padicValRat.mul ha' hb']
      exact add_nonneg ha hb

private theorem val_two : padicValRat 2 2 = 1 :=
  padicValRat.self (p := 2) (by decide)

/-- Exact valuation of the last weight, and integrality of all cleared weights. -/
theorem sharp_loss {e x : ℚ} {c : ℕ → ℚ} {A d m : ℕ} (he : e ≠ 0) (hx : x ≠ 0)
    (ve : padicValRat 2 e = -(A:ℤ)) (vx : padicValRat 2 x = -(d:ℤ))
    (hc : ∀ r, c r ∈ twoIntegral) (hzero : c 0 = 1) :
    (∀ j, (2:ℚ)^(A+m*d) * weight e x c m j ∈ twoIntegral) ∧
      padicValRat 2 (weight e x c m m) = -((A+m*d : ℕ):ℤ) := by
  have clear (v : ℚ) (b : ℕ) (hv : v ≠ 0) (h : padicValRat 2 v = -(b:ℤ)) :
      (2:ℚ)^b * v ∈ twoIntegral := by
    change 0 ≤ padicValRat 2 _
    rw [padicValRat.mul (pow_ne_zero _ (by decide)) hv, padicValRat.pow, val_two, h]
    simp
  refine ⟨clear_weights twoIntegral (clear e A he ve) (clear x d hx vx) hc, ?_⟩
  rw [last_weight _ _ hzero, padicValRat.mul he (pow_ne_zero _ hx), padicValRat.pow, ve, vx]
  push_cast
  ring

private theorem val_prod {I : Type*} (s : Finset I) (f : I → ℚ) (h : ∀ i ∈ s, f i ≠ 0) :
    padicValRat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, padicValRat.mul (h i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hs), ih hs]

/-- Direct valuation of the concrete normalized CRT product at the origin. -/
theorem outer_origin_val (s : Finset ℚ) (q : ℚ → ℕ) (t : ℚ) (hz : 0 ∉ s) :
    padicValRat 2 ((outer s q t).eval 0) =
      ∑ v ∈ s.erase t, (q v : ℤ)*(padicValRat 2 v - padicValRat 2 (t-v)) := by
  classical
  have h₁ (v : ℚ) (hv : v ∈ s.erase t) : t-v ≠ 0 := sub_ne_zero.mpr (ne_of_mem_erase hv).symm
  have h₂ (v : ℚ) (hv : v ∈ s.erase t) : -v ≠ 0 :=
    neg_ne_zero.mpr fun he => hz (he ▸ mem_of_mem_erase hv)
  simp only [outer, eval_mul, eval_C, eval_prod, modulus, eval_pow, eval_sub, eval_X, zero_sub]
  rw [padicValRat.mul (inv_ne_zero (prod_ne_zero_iff.mpr (fun v hv => pow_ne_zero _ (h₁ v hv))))
    (prod_ne_zero_iff.mpr (fun v hv => pow_ne_zero _ (h₂ v hv))), padicValRat.inv,
    val_prod _ _ (fun v hv => pow_ne_zero _ (h₁ v hv)), val_prod _ _ (fun v hv => pow_ne_zero _ (h₂ v hv))]
  simp_rw [padicValRat.pow, padicValRat.neg, mul_sub, sum_sub_distrib]
  abel

#print axioms outer_origin_val
#print axioms sharp_loss
end ModeCount.Hermite
