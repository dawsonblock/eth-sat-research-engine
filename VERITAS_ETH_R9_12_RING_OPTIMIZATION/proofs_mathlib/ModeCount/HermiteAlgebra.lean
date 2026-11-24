import ModeCount.HermiteCRT

namespace ModeCount.Hermite
open Polynomial Finset
open scoped Polynomial
variable {K R : Type*} [Field K] [DecidableEq K] [CommRing R] [Nontrivial R]
variable (f : K →+* R)

noncomputable def modR (q : K → ℕ) (t : K) : R[X] :=
  (modulus q t).map f

private theorem modR_monic (q : K → ℕ) (t : K) : (modR f q t).Monic :=
  ((monic_X_sub_C t).pow (q t)).map f

/-- Apply field-derived outer weights and reciprocals to jets with coefficients
in any commutative lift algebra, including K[V]/(V^ℓ). -/
noncomputable def algebraRecover (s : Finset K) (q : K → ℕ) (jet : K → R[X]) :=
  ∑ t ∈ s, (outer s q t).map f *
    (((inverseJet (outer s q t) (q t)).map f * jet t) %ₘ modR f q t)

theorem algebra_reconstruct_exact (s : Finset K) (q : K → ℕ) (F : R[X]) (jet : K → R[X])
    (hj : ∀ t ∈ s, modR f q t ∣ jet t-F)
    (hd : F.degree < (∏ t ∈ s, modR f q t).degree) : algebraRecover f s q jet = F := by
  classical
  let w := fun t => (outer s q t).map f
  let v := fun t => (inverseJet (outer s q t) (q t)).map f * jet t
  let term := fun t => w t * (v t %ₘ modR f q t)
  have hm := monic_prod_of_monic s (modR f q) (fun t _ => modR_monic f q t)
  change (∑ t ∈ s, term t) = F
  have hdeg : (∑ t ∈ s, term t).degree < (∏ t ∈ s, modR f q t).degree := by
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hd)).mpr
    intro t ht
    let other := ∏ j ∈ s.erase t, modR f q j
    have hn : other ≠ 0 := (monic_prod_of_monic _ _ fun j _ => modR_monic f q j).ne_zero
    have houter : (w t).degree ≤ other.degree := by
      dsimp [w, outer, other, modR]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      exact (degree_mul_le ..).trans (by simpa using add_le_add_left (degree_C_le (a := _)) _)
    rw [← prod_erase_mul s (modR f q) ht, (modR_monic f q t).degree_mul]
    exact (degree_mul_le ..).trans_lt ((add_le_add_left houter _).trans_lt
      (WithBot.add_lt_add_left (degree_ne_bot.mpr hn) (degree_modByMonic_lt _ (modR_monic f q t))))
  rw [← (modByMonic_eq_self_iff hm).mpr hdeg]
  refine (modByMonic_eq_of_dvd_sub hm ?_).trans ((modByMonic_eq_self_iff hm).mpr hd)
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    have hc : IsCoprime (modulus q i) (modulus q j) :=
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    exact hc.map (mapRingHom f)
  · intro t ht
    rw [← add_sum_erase s term ht]
    have diagonal : modR f q t ∣ term t-F := by
      have h := map_dvd (mapRingHom f) (weight_congr_one s q t)
      change modR f q t ∣ (outer s q t * inverseJet (outer s q t) (q t) - 1).map f at h
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one] at h
      have hr := dvd_mul_of_dvd_right (dvd_modByMonic_sub (v t) (modR f q t)) (w t)
      convert dvd_add hr (dvd_add (dvd_mul_of_dvd_left h (jet t)) (hj t ht)) using 1 <;>
        dsimp [term, v, w] <;> ring
    have off : modR f q t ∣ ∑ j ∈ s.erase t, term j := by
      apply Finset.dvd_sum
      intro j hj'
      have hh : modulus q t ∣ ∏ i ∈ s.erase j, modulus q i :=
        dvd_prod_of_mem _ (mem_erase.mpr ⟨(ne_of_mem_erase hj').symm, ht⟩)
      have hw : modulus q t ∣ outer s q j := dvd_mul_of_dvd_right hh _
      exact dvd_mul_of_dvd_left (map_dvd (mapRingHom f) hw) _
    convert dvd_add diagonal off using 1 <;> ring

/-- Actual scaled jets in the coefficient algebra, with the nonzero scale inverted
in the lift field. No assumption about products of nonzero elements in R. -/
theorem algebra_scaled_correct (s : Finset K) (q : K → ℕ) (F : R[X]) (α : K) (ha : α ≠ 0)
    (hd : F.degree < (∏ t ∈ s, modR f q t).degree) :
    algebraRecover f s q (fun t => ((F.comp (C (f α)*X + C (f t))) %ₘ X^(q t)).comp
      (C (f α⁻¹)*(X-C (f t)))) = F := by
  apply algebra_reconstruct_exact _ _ _ _ _ _ hd
  intro t _
  let g := F.comp (C (f α)*X + C (f t))
  let z : R[X] := C (f α⁻¹)*(X-C (f t))
  have unit : f α * f α⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  have hinv : (C (f α)*X+C (f t)).comp z = X := by
    simp [z, add_comp, mul_comp, ← mul_assoc, ← C_mul, unit]
  have hg : g.comp z = F := by simp only [g, comp_assoc, hinv, comp_X]
  obtain ⟨r, hr⟩ := dvd_modByMonic_sub g (X^q t)
  use C (f α⁻¹) ^ q t * r.comp z
  change (g %ₘ X^q t).comp z - F = _
  rw [← hg, ← sub_comp, hr, mul_comp, pow_comp, X_comp]
  simp only [z, mul_pow, modR, modulus, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  ring

#print axioms algebra_scaled_correct
end ModeCount.Hermite
