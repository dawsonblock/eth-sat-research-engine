import Mathlib.Tactic.FieldSimp
import ModeCount.HermiteCRT
import ModeCount.HermitePrecision
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace ModeCount.Hermite
open Finset Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

/-- Evaluation of the true polynomial remainder on dividing by X^(m+1). -/
theorem eval_prefix (u : K[X]) (x : K) (m : ℕ) :
    (u %ₘ X^(m+1)).eval x = ∑ j ∈ range (m+1), u.coeff j * x^j := by
  have hd : (u %ₘ X^(m+1)).natDegree < m+1 := by
    have h := natDegree_modByMonic_lt u ((monic_X (R:=K)).pow (m+1))
      (show (X:K[X])^(m+1) ≠ 1 by intro he; have := congrArg natDegree he; simp at this)
    simpa using h
  rw [eval_eq_sum_range' hd]
  refine sum_congr rfl fun j hj => ?_
  have := X_pow_dvd_iff.mp (dvd_modByMonic_sub u (X^(m+1))) j (mem_range.mp hj)
  rw [coeff_sub, sub_eq_zero] at this
  rw [this]

/-- The actual truncated quotient's response to a unit error in Taylor
coefficient j. This identifies the denominator functional with polynomial
arithmetic on the local jet, including every reciprocal-series coefficient. -/
theorem basis_weight (e x : K) (v : K[X]) (m j : ℕ) (hj : j ≤ m) :
    e * ((v * X^j) %ₘ X^(m+1)).eval x = weight e x v.coeff m j := by
  rw [eval_prefix, weight]
  congr 1
  have split : m+1 = j+(m+1-j) := by omega
  conv_lhs => arg 1; rw [split]
  rw [sum_range_add]
  have hz : (∑ n ∈ range j, (v*X^j).coeff n * x^n) = 0 := by
    apply sum_eq_zero
    intro n hn
    simp [coeff_mul_X_pow', Nat.not_le.mpr (mem_range.mp hn)]
  rw [hz, zero_add]
  refine sum_congr rfl fun r _ => ?_
  simp [coeff_mul_X_pow', Nat.add_comm]

/-- Linearity for arbitrary independently lifted jets. -/
theorem eval_jet_weights (e x : K) (v : K[X]) (m : ℕ) (jet : ℕ → K) :
    e * ((v * (∑ j ∈ range (m+1), C (jet j)*X^j)) %ₘ X^(m+1)).eval x =
      ∑ j ∈ range (m+1), jet j * weight e x v.coeff m j := by
  let q := (X:K[X])^(m+1)
  let L := modByMonicHom q
  have lin (f : K[X]) : L f = f %ₘ q := rfl
  rw [mul_sum]
  change e * (L (∑ j ∈ range (m+1), v*(C (jet j)*X^j))).eval x = _
  rw [map_sum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [show v*(C (jet j)*X^j) = jet j • (v*X^j) by rw [smul_eq_C_mul]; ring, map_smul, lin,
    smul_eq_C_mul, eval_mul, eval_C, mul_left_comm]
  rw [basis_weight _ _ _ _ _ (by have := mem_range.mp hj; omega)]

private theorem shift_rem (u : K[X]) (t α : K) (ha : α ≠ 0) (n : ℕ) :
    (u %ₘ (X-C t)^n).comp (C α*X+C t) = u.comp (C α*X+C t) %ₘ X^n := by
  cases n with
  | zero => simp
  | succ m =>
    let z := C α*X+C t
    let v := u %ₘ (X-C t)^(m+1)
    have hn : ((X-C t : K[X])^(m+1)).natDegree = m+1 := by simp
    have hd : v.natDegree < m+1 := by
      rw [← hn]
      exact natDegree_modByMonic_lt u ((monic_X_sub_C t).pow _) (by intro H; rw [H] at hn; simp at hn)
    have hz : z.natDegree = 1 := by simp [z, natDegree_C_mul_X _ ha]
    have hb : (v.comp z).degree < ((X:K[X])^(m+1)).degree := by
      apply degree_lt_degree
      exact (natDegree_comp_le.trans (by rw [hz, mul_one])).trans_lt (by simpa using hd)
    change v.comp z = _ %ₘ _
    rw [← (modByMonic_eq_self_iff ((monic_X (R:=K)).pow _)).mpr hb]
    apply modByMonic_eq_of_dvd_sub ((monic_X (R:=K)).pow _)
    obtain ⟨r,hr⟩ := dvd_modByMonic_sub u ((X-C t)^(m+1))
    use (C α)^(m+1) * r.comp z
    change v.comp z-u.comp z = _
    rw [← sub_comp, show v-u = _ from hr, mul_comp, pow_comp]
    simp only [sub_comp, X_comp, C_comp, z, add_sub_cancel_right, mul_pow]
    ring

private theorem coeff_prefix_dvd (f : K[X]) (n : ℕ) :
    X^n ∣ f - ∑ j ∈ range n, C (f.coeff j)*X^j := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  simp [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hj, mem_range.mpr hj]

/-- Scalar version of the manuscript's formula, directly in terms of
the normalized product, its reciprocal coefficients and the scaled jet of F.
Zero-multiplicity nodes contribute an empty sum. -/
theorem origin_functional (s : Finset K) (q : K → ℕ) (F : K[X]) (α : K) (ha : α ≠ 0)
    (hd : F.degree < (∏ t ∈ s, modulus q t).degree) :
    F.eval 0 = ∑ t ∈ s, ∑ j ∈ range (q t), (F.comp (C α*X+C t)).coeff j *
      weight ((outer s q t).eval 0) (-t/α)
        (inverseJet ((outer s q t).comp (C α*X+C t)) (q t)).coeff (q t-1) j := by
  have H := congrArg (fun g : K[X] => g.eval 0)
    (reconstruct_exact s q F (fun _ => F) (fun _ _ => by simp) hd).symm
  refine H.trans ?_
  simp only [reconstruct, eval_finsetSum, eval_mul]
  refine sum_congr rfl fun t _ => ?_
  let z := C α*X+C t
  let x := -t/α
  have hx : z.eval x = 0 := by
    simp only [z, x, eval_add, eval_mul, eval_C, eval_X]
    field_simp; ring
  let v := inverseJet ((outer s q t).comp z) (q t)
  have hv : (inverseJet (outer s q t) (q t)).comp z = v := by simp [v, inverseJet, Polynomial.sum_comp, pow_comp, sub_comp]
  have hr := congrArg (fun g : K[X] => g.eval x)
    (shift_rem (inverseJet (outer s q t) (q t) * F) t α ha (q t))
  simp only [eval_comp, mul_comp] at hr
  change (((inverseJet (outer s q t) (q t)*F) %ₘ modulus q t).eval (z.eval x)) = _ at hr
  rw [hx] at hr
  rw [hr]
  change (outer s q t).eval 0 * ((((inverseJet (outer s q t) (q t)).comp z)*F.comp z) %ₘ X^(q t)).eval x = _
  rw [hv]
  cases he : q t with
  | zero => simp
  | succ m =>
    rw [show m+1-1=m by omega, ← eval_jet_weights]
    have hmod := modByMonic_eq_of_dvd_sub ((monic_X (R:=K)).pow (m+1))
      (show X^(m+1) ∣ v * F.comp z - v*(∑ j ∈ range (m+1), C ((F.comp z).coeff j)*X^j) by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right (coeff_prefix_dvd _ _) _)
    simpa only [v, he] using congrArg (fun g : K[X] => (outer s q t).eval 0*g.eval x) hmod

#print axioms origin_functional
#print axioms basis_weight
#print axioms eval_jet_weights
end ModeCount.Hermite
