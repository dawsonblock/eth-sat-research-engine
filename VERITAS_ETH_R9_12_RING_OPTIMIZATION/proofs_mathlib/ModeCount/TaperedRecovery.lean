import ModeCount.HermiteDegree
import ModeCount.HermiteFunctional

namespace ModeCount.Hermite
open Finset Polynomial
open scoped Polynomial

/-- Scalar weights computed on the signed manuscript grid in the lift field. -/
noncomputable def gridWeight (a u h : ℕ) (t : ℚ) (j : ℕ) :=
  let S := grid (a+1) (2^a)
  let q := taper u h
  let α := (2:ℚ)^(a+1)
  let E := outer S q t
  weight (E.eval 0) (-t/α) (inverseJet (E.comp (C α*X+C t)) (q t)).coeff (q t-1) j

def allowance (a M h : ℕ) (t : ℚ) := 8*h*2^(a-(padicValRat 2 t).toNat)+8*M*(a+1)

def levelLoss (a u h i : ℕ) :=
  h*weighted (u-i) (a-i) + (h*(u-i)-1)*(a-i+1)

theorem levelLoss_closed (a u h i : ℕ) (hi : i≤u) (hu : u≤a) :
    let n := a-i
    let k := u-i
    levelLoss a u h i = h*(6*2^n-(2*k+6)*2^(n-k)-k*(n+2))+(h*k-1)*(n+1) := by
  dsimp only [levelLoss]
  congr 2
  have eq : (u-i)+(a-u)=a-i := by omega
  have sub : a-i-(u-i)=a-u := by omega
  have h := closedForm (u-i) (a-u)
  rw [eq] at h
  rw [sub]
  omega

theorem level_weight_spec (a u M : ℕ) (hu : u ≤ a) (hM : u ≤ M) (t : ℚ)
    (ht : t ∈ grid (a+1) (2^a)) (j : ℕ) (hj : j < taper u ((3*M+u-1)/u) t) :
    let h := (3*M+u-1)/u
    let i := (padicValRat 2 t).toNat
    (2:ℚ)^(levelLoss a u h i) * gridWeight a u ((3*M+u-1)/u) t j ∈ twoIntegral ∧ i<u ∧
      levelLoss a u h i ≤ allowance a M h t ∧
      padicValRat 2 (gridWeight a u h t (taper u h t-1)) = -(levelLoss a u h i : ℤ) := by
  obtain ⟨idx,hidx,rfl⟩ := mem_image.mp ht
  let h := (3*M+u-1)/u
  let c := 2^a
  let i := padicValInt 2 ((idx:ℤ)-c)
  have hv : (padicValRat 2 (point c idx)).toNat = i := by
    unfold point
    rw [padicValRat.of_int, Int.toNat_natCast]
  let k := u-i
  let n := a-i
  have hu' : i<u := by
    change j < h*(u-(padicValRat 2 (point c idx)).toNat) at hj
    rw [hv] at hj
    by_contra! hle
    simp [Nat.sub_eq_zero_of_le hle] at hj
  have hk : i+k=u := by dsimp [k]; omega
  have hn : i+n=a := by dsimp [n]; omega
  have hq : taper u h (point c idx) = h*k := by simp [taper, hv, k]
  have hqpos : 0<h*k := by have : j < h*k := hq ▸ hj; omega
  let m := h*k-1
  have hm : m+1=h*k := by dsimp [m]; omega
  have hc : c < 2^(i+n+1) := by rw [hn, pow_succ]; dsimp [c]; have := Nat.two_pow_pos a; omega
  have ht' : idx < 2^(i+n+1) := by rw [hn]; exact mem_range.mp (mem_of_mem_erase hidx)
  have H := (grid_sharp_jet i k n h c idx m hc ht' (ne_of_mem_erase hidx) rfl hm)
  simp only [hk, hn] at H
  have integral := H.1 j
  let guard := h*weighted k n + m*(n+1)
  have hw : (2:ℚ)^guard * gridWeight a u h (point c idx) j ∈ twoIntegral := by
    simpa only [gridWeight, hq, guard, m] using integral
  let budget := allowance a M h (point c idx)
  have hb : guard ≤ budget := by
    simpa [guard, budget, allowance, hv, h, n, m, k] using manuscript_precision M a u i 0 hu' hu hM
  change (2:ℚ)^(levelLoss a u h (padicValRat 2 (point c idx)).toNat) *
    gridWeight a u h (point c idx) j ∈ twoIntegral ∧
    (padicValRat 2 (point c idx)).toNat<u ∧ levelLoss a u h (padicValRat 2 (point c idx)).toNat≤budget ∧
    padicValRat 2 (gridWeight a u h (point c idx) (taper u h (point c idx)-1)) =
      -(levelLoss a u h (padicValRat 2 (point c idx)).toNat : ℤ)
  rw [hv]
  refine ⟨hw,hu',hb,?_⟩
  simpa only [gridWeight,hq,levelLoss, hv] using H.2

theorem scheduled_weight_integral (a u M : ℕ) (hu : u ≤ a) (hM : u ≤ M) (t : ℚ)
    (ht : t ∈ grid (a+1) (2^a)) (j : ℕ) (hj : j < taper u ((3*M+u-1)/u) t) :
    (2:ℚ)^(allowance a M ((3*M+u-1)/u) t) * gridWeight a u ((3*M+u-1)/u) t j ∈ twoIntegral := by
  obtain ⟨hw,_,hb,_⟩ := level_weight_spec a u M hu hM t ht j hj
  let h := (3*M+u-1)/u
  let g := levelLoss a u h (padicValRat 2 t).toNat
  let budget := allowance a M h t
  have H' := twoIntegral.mul_mem (twoIntegral.pow_mem
    (show (2:ℚ) ∈ twoIntegral by simpa using twoIntegral.add_mem twoIntegral.one_mem twoIntegral.one_mem) (budget-g)) hw
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb] at H'

/-- Recovery from independently chosen modular jet representatives. The output
error is an integral multiple of 2^p at the origin, coordinate by coordinate.
The hypotheses on F and the lifts are the manuscript degree and input precision. -/
theorem tapered_recovery (a u M p : ℕ) (hpos : 0 < u) (hu : u ≤ a) (hM : u ≤ M) (F : ℚ[X])
    (jet : ℚ → ℕ → ℚ) :
    let S := grid (a+1) (2^a)
    let h := (3*M+u-1)/u
    let q := taper u h
    let actual := fun t j => (F.comp (C ((2:ℚ)^(a+1))*X+C t)).coeff j
    F.natDegree ≤ M*(2*2^a-1) →
    (∀ t ∈ S, ∀ j < q t, ∃ e ∈ twoIntegral,
      jet t j-actual t j = (2:ℚ)^(p+allowance a M h t)*e) →
    ∃ e ∈ twoIntegral, (∑ t ∈ S, ∑ j ∈ range (q t), jet t j * gridWeight a u h t j) -
        F.eval 0 = (2:ℚ)^p*e := by
  dsimp only
  intro hd herr
  let S := grid (a+1) (2^a)
  let h := (3*M+u-1)/u
  let q := taper u h
  let act := fun (t : ℚ) j => (F.comp (C ((2:ℚ)^(a+1))*X+C t)).coeff j
  let w := gridWeight a u h
  have here (t : ℚ) (ht : t ∈ S) :
      ∃ e ∈ twoIntegral, (∑ j ∈ range (q t), jet t j*w t j) -
        (∑ j ∈ range (q t), act t j*w t j) = (2:ℚ)^p*e := by
    simpa only [mul_comm (w t _) _] using
      sum_lift_errors twoIntegral (range (q t)) p (fun _ => allowance a M h t) (w t) (act t) (jet t)
        (fun j hj => scheduled_weight_integral a u M hu hM t ht j (mem_range.mp hj))
        (fun j hj => herr t ht j (mem_range.mp hj))
  have H := origin_functional S q F ((2:ℚ)^(a+1)) (pow_ne_zero _ (by decide)) (grid_degree hpos hM F hd)
  change F.eval 0 = ∑ t ∈ S, ∑ j ∈ range (q t), act t j*w t j at H
  rw [H, ← sum_sub_distrib]
  choose err memerr eqerr using fun t : ↥S => here t t.property
  refine ⟨∑ t : ↥S, err t, twoIntegral.sum_mem (fun t _ => memerr t), ?_⟩
  rw [← sum_coe_sort, mul_sum]
  exact sum_congr rfl (fun t _ => eqerr t)

#print axioms tapered_recovery
end ModeCount.Hermite
