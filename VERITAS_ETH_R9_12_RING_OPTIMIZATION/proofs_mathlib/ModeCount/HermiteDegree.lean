import ModeCount.HermiteResidues

namespace ModeCount.Hermite
open Finset Polynomial
open scoped Polynomial

/-- Include all odd signed grid representatives, each of multiplicity hu.
The manuscript's ceiling gives strictly more conditions than the maximum
degree of the deformed M-wire contraction. -/
theorem grid_degree {a M u : ℕ} (hu : 0<u) (hM : u≤M) (F : ℚ[X])
    (hf : F.natDegree ≤ M*(2*2^a-1)) :
    let S := grid (a+1) (2^a)
    let h := (3*M+u-1)/u
    F.degree < (∏ t ∈ S, modulus (taper u h) t).degree := by
  classical
  let h := (3*M+u-1)/u
  let c := 2^a
  let E := (range (2^(a+1))).erase c
  let odd := E.filter (fun x : ℕ => padicValInt 2 ((x:ℤ)-c)=0)
  have count : odd.card = c := by
    have eq : odd = (range (2^(1+a))).filter (fun x => x % 2 = (c+1) % 2) := by
      ext x
      have hv := valuation_shell x c 0
      simp only [pow_zero, zero_add, pow_one] at hv
      simp only [odd,E,mem_filter,mem_erase,mem_range,← hv]
      have ha : a+1=1+a := by omega
      rw [ha]
      tauto
    rw [eq]
    simpa [c] using shell_count 0 a c
  have hceil : 3*M ≤ h*u := by
    have he := Nat.div_add_mod (3*M+u-1) u
    have rem := Nat.mod_lt (3*M+u-1) hu
    dsimp [h]; rw [Nat.mul_comm u] at he; omega
  have total : c*(h*u) ≤ ∑ t ∈ grid (a+1) c, taper u h t := by
    have inj : Function.Injective (point c) := by intro x y h; simpa [point] using h
    rw [grid, sum_image inj.injOn]
    conv_lhs => rw [← count]
    change odd.card*(h*u) ≤ ∑ x ∈ E, taper u h (point c x)
    calc odd.card*(h*u) = ∑ _x ∈ odd, h*u := by simp
         _ = ∑ x ∈ odd, taper u h (point c x) := sum_congr rfl fun x hx => by
           have hv := (mem_filter.mp hx).2
           change h*u = h*(u-(padicValRat 2 (point c x)).toNat)
           unfold point
           rw [padicValRat.of_int, Int.toNat_natCast, hv, Nat.sub_zero]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
  apply degree_lt_degree
  rw [natDegree_prod_of_monic _ _ (fun t _ => (monic_X_sub_C t).pow _)]
  simp only [modulus, natDegree_pow, natDegree_X_sub_C, mul_one]
  apply hf.trans_lt
  apply lt_of_lt_of_le _ total
  have hpos : 0<c := Nat.two_pow_pos a
  have ho := Nat.mul_le_mul_left c hceil
  change M*(2*c-1) < c*(h*u)
  have hlt := Nat.mul_lt_mul_of_pos_left (show 2*c-1 < 3*c by omega) (show 0<M by omega)
  have eq : M*(3*c)=c*(3*M) := by ring
  omega

#print axioms grid_degree
end ModeCount.Hermite
