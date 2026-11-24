import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

namespace ModeCount.Hermite
open Polynomial Finset
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def modulus (q : K → ℕ) (t : K) : K[X] := (X - C t) ^ q t

/-- Product over the other nodes, normalized to have value one at t. -/
noncomputable def outer (s : Finset K) (q : K → ℕ) (t : K) : K[X] :=
  let p := ∏ v ∈ s.erase t, modulus q v
  C ((p.eval t)⁻¹) * p

theorem outer_self (s : Finset K) (q : K → ℕ) (t : K) :
    (outer s q t).eval t = 1 := by
  classical
  simp only [outer, eval_mul, eval_C, eval_prod, modulus, eval_pow, eval_sub, eval_X, eval_C]
  apply inv_mul_cancel₀
  exact prod_ne_zero_iff.mpr fun v hv => pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_erase hv).symm)

/-- The truncated geometric inverse uses the nilpotence of 1-E modulo (X-t)^q. -/
noncomputable def inverseJet (e : K[X]) (n : ℕ) : K[X] :=
  ∑ j ∈ range n, (1-e)^j

theorem weight_congr_one (s : Finset K) (q : K → ℕ) (t : K) :
    modulus q t ∣ outer s q t * inverseJet (outer s q t) (q t) - 1 := by
  let e := outer s q t
  have hroot : X - C t ∣ 1-e := dvd_iff_isRoot.mpr (by simp [IsRoot, e, outer_self])
  have hgeo := geom_sum_mul_neg (1-e) (q t)
  change modulus q t ∣ e * (∑ j ∈ range (q t), (1-e)^j) - 1
  rw [show e * (∑ j ∈ range (q t), (1-e)^j) - 1 = -((1-e)^q t) by linear_combination hgeo]
  exact dvd_neg.mpr (pow_dvd_pow_of_dvd hroot _)

/-- Recover from the residue polynomials (equivalently, local jets in the X-t basis). -/
noncomputable def reconstruct (s : Finset K) (q : K → ℕ) (jets : K → K[X]) : K[X] :=
  ∑ t ∈ s, outer s q t * ((inverseJet (outer s q t) (q t) * jets t) %ₘ modulus q t)

theorem reconstruct_exact (s : Finset K) (q : K → ℕ) (f : K[X])
    (jets : K → K[X]) (hjet : ∀ t ∈ s, modulus q t ∣ jets t - f)
    (hdeg : f.degree < (∏ t ∈ s, modulus q t).degree) :
    reconstruct s q jets = f := by
  classical
  let localCoeff := fun t => inverseJet (outer s q t) (q t) * jets t
  let term := fun t => outer s q t * (localCoeff t %ₘ modulus q t)
  have hm : (∏ t ∈ s, modulus q t).Monic := monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C t).pow _
  change (∑ t ∈ s, term t) = f
  have hsum : (∑ t ∈ s, term t).degree < (∏ t ∈ s, modulus q t).degree := by
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hdeg)).mpr
    intro t ht
    let other := ∏ v ∈ s.erase t, modulus q v
    have hn : other ≠ 0 := (monic_prod_of_monic _ _ fun v _ => (monic_X_sub_C v).pow (q v)).ne_zero
    have houter : (outer s q t).degree ≤ other.degree := by
      unfold outer
      rw [degree_mul]
      simpa [other] using add_le_add_left (degree_C_le (a := (other.eval t)⁻¹)) other.degree
    rw [← prod_erase_mul s (modulus q) ht]
    unfold term
    simp only [degree_mul]

    exact (add_le_add_left houter _).trans_lt (WithBot.add_lt_add_left (degree_ne_bot.mpr hn)
      (degree_modByMonic_lt _ ((monic_X_sub_C t).pow _)))
  rw [← (modByMonic_eq_self_iff hm).mpr hsum]
  refine (modByMonic_eq_of_dvd_sub hm ?_).trans ((modByMonic_eq_self_iff hm).mpr hdeg)
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
  · intro t ht
    rw [← add_sum_erase s term ht]
    have diag : modulus q t ∣ term t - f := by
      have h := dvd_mul_of_dvd_left (weight_congr_one s q t) (jets t)
      have hr := dvd_mul_of_dvd_right (dvd_modByMonic_sub (localCoeff t) (modulus q t)) (outer s q t)
      convert dvd_add hr (dvd_add h (hjet t ht)) using 1 <;> dsimp [term, localCoeff] <;> ring
    have off : modulus q t ∣ ∑ j ∈ s.erase t, term j := by
      apply Finset.dvd_sum
      intro j hj
      have hd : modulus q t ∣ ∏ v ∈ s.erase j, modulus q v :=
        dvd_prod_of_mem _ (mem_erase.mpr ⟨(ne_of_mem_erase hj).symm, ht⟩)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    convert dvd_add diag off using 1 <;> ring

/-- Convert the supplied q scaled Taylor coefficients back to the T basis. -/
noncomputable def fromScaled (t α : K) (q : ℕ) (localJet : K[X]) : K[X] :=
  (localJet %ₘ X^q).comp (C α⁻¹ * (X - C t))

theorem scaled_correct (s : Finset K) (q : K → ℕ) (f : K[X]) (α : K) (ha : α ≠ 0)
    (hdeg : f.degree < (∏ t ∈ s, modulus q t).degree) :
    reconstruct s q (fun t => fromScaled t α (q t) (f.comp (C α * X + C t))) = f := by
  apply reconstruct_exact _ _ _ _ _ hdeg
  intro t _
  let g := f.comp (C α * X + C t)
  let w : K[X] := C α⁻¹ * (X-C t)
  have hinv : (C α * X + C t).comp w = X := by
    simp [w, add_comp, mul_comp, ← mul_assoc, ← C_mul, ha]
  have hg : g.comp w = f := by simp only [g, comp_assoc, hinv, comp_X]
  obtain ⟨r, hr⟩ := dvd_modByMonic_sub g (X^q t)
  use C α⁻¹ ^ q t * r.comp w
  change (g %ₘ X^q t).comp w - f = _
  rw [← hg, ← sub_comp, hr, mul_comp, pow_comp, X_comp]
  simp only [w, mul_pow, modulus]
  ring

#print axioms scaled_correct
#print axioms reconstruct_exact
end ModeCount.Hermite
