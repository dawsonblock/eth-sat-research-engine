import ModeCount.HermiteCRT

namespace ModeCount.PointInterpolation
open Polynomial
open scoped Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]

noncomputable def basis : List R → R[X]
  | [] => 1
  | x::xs => (X-C x)*basis xs

/-- Head is the last processed point. The update is the scalar division and
basis correction used by interpolate_values, over any creation-precision ring. -/
noncomputable def newton (sample : R → R) : List R → R[X]
  | [] => 0
  | x::xs =>
    let P := newton sample xs
    P + C ((sample x - P.eval x)*Ring.inverse ((basis xs).eval x)) * basis xs

theorem basis_monic (xs : List R) : (basis xs).Monic := by
  induction xs with
  | nil => exact monic_one
  | cons x xs ih => exact (monic_X_sub_C x).mul ih

theorem basis_degree (xs : List R) : (basis xs).degree = (xs.length : ℕ) := by
  induction xs with
  | nil => simp [basis]
  | cons x xs ih => simp [basis, (basis_monic xs).degree_mul, degree_X_sub_C, ih, add_comm]

private theorem basis_unit (x : R) (xs : List R) (h : ∀ y ∈ xs, IsUnit (x-y)) :
    IsUnit ((basis xs).eval x) := by
  induction xs with
  | nil => simp [basis]
  | cons y ys ih =>
    simpa only [basis, eval_mul, eval_sub, eval_X, eval_C] using
      (h y (by simp)).mul (ih (fun z hz => h z (by simp [hz])))

theorem residual (F : R[X]) (sample : R → R) (xs : List R)
    (hp : xs.Pairwise (fun x y => IsUnit (x-y))) (hs : ∀ x ∈ xs, sample x = F.eval x) :
    basis xs ∣ F-newton sample xs := by
  induction xs with
  | nil => simp [basis]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hp
    obtain ⟨Q,hQ⟩ := ih ht (fun y hy => hs y (by simp [hy]))
    let b := basis xs
    let P := newton sample xs
    have hu := basis_unit x xs hx
    have ev := congrArg (fun p : R[X] => p.eval x) hQ
    simp only [eval_sub, eval_mul] at ev
    have hc : (sample x - P.eval x) * Ring.inverse (b.eval x) = Q.eval x := by
      rw [hs x (by simp)]
      change (F.eval x - (newton sample xs).eval x) * Ring.inverse ((basis xs).eval x) = _
      rw [ev, mul_comm ((basis xs).eval x), Ring.mul_inverse_cancel_right _ _ hu]
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (Q-C (Q.eval x)) x by simp [IsRoot])
    use q
    change F-(P+C ((sample x-P.eval x)*Ring.inverse (b.eval x))*b) = ((X-C x)*b)*q
    rw [hc]
    change F-P=b*Q at hQ
    linear_combination (norm := ring_nf) hQ + b*hq

theorem degree_newton (sample : R → R) (xs : List R) :
    (newton sample xs).degree < (xs.length : ℕ) := by
  induction xs with
  | nil => simp [newton]
  | cons x xs ih =>
    rw [newton]
    apply degree_add_le _ _ |>.trans_lt
    apply max_lt
    · exact ih.trans (by exact_mod_cast Nat.lt_succ_self xs.length)
    · apply (degree_mul_le ..).trans_lt
      apply (add_le_add_left (degree_C_le (a := _)) _).trans_lt
      rw [zero_add, basis_degree]
      exact_mod_cast Nat.lt_succ_self xs.length

theorem newton_exact (F : R[X]) (sample : R → R) (xs : List R)
    (hp : xs.Pairwise (fun x y => IsUnit (x-y))) (hs : ∀ x ∈ xs, sample x = F.eval x)
    (hd : F.degree < (xs.length : ℕ)) : newton sample xs = F := by
  have hm := basis_monic xs
  have h := (modByMonic_eq_of_dvd_sub hm (residual F sample xs hp hs)).symm
  simpa only [(modByMonic_eq_self_iff hm).mpr (basis_degree xs ▸ hd),
    (modByMonic_eq_self_iff hm).mpr (basis_degree xs ▸ degree_newton sample xs)] using h

#print axioms newton_exact
end ModeCount.PointInterpolation
