import ModeCount.Valuation
import ModeCount.KernelLift

namespace ModeCount.Normalized
open Finset
variable {R : Type*} [CommRing R]

/-- The sum of the extracted powers used by Kernel.value minus the valuation
of the common derivative. Indices are the grid translated to 0,...,2^K-1. -/
theorem kept_exponents (K n center d : ℕ) (hn : n < 2^K) (hc : center < 2^K)
    (hd : d < 2^K) :
    (∑ m ∈ (range (2^K)).erase d, if m=n then K else val2 ((n:ℤ)-m)) =
      (prodAbs (2^K) center).factorization 2 +
      if d=n then 0 else K-val2 ((n:ℤ)-d) := by
  classical
  let v := fun m : ℕ => val2 ((n:ℤ)-m)
  let e := fun m : ℕ => if m=n then K else v m
  have h : ∑ m ∈ (range (2^K)).erase n, e m = (prodAbs (2^K) center).factorization 2 := by
    rw [factorization_prodAbs_eq K center n hc hn, prodAbs, Nat.factorization_prod]
    · simp only [Finset.sum_apply, Finsupp.finset_sum_apply]
      apply sum_congr rfl
      intro m hm
      simp [e, v, (mem_erase.mp hm).1, val2]
    · intro m hm
      simp only [mem_erase] at hm
      simp; omega
  have hn' := add_sum_erase (range (2^K)) e (mem_range.mpr hn)
  have hd' := add_sum_erase (range (2^K)) e (mem_range.mpr hd)
  change (∑ m ∈ (range (2^K)).erase d, e m) = _
  by_cases he : d=n
  · subst d; simp [h]
  · rw [if_neg he]
    rw [show e n = K by simp [e], h] at hn'
    rw [show e d = val2 ((n:ℤ)-d) by simp [e,v,he]] at hd'
    have hv := val2_lt (d := (n:ℤ)-d) (by omega) (show ((n:ℤ)-d).natAbs < 2^K by omega)
    omega

theorem removed_exponent (K n center d : ℕ) (hn : n < 2^K) (hc : center < 2^K)
    (hd : d < 2^K) :
    (∑ m ∈ (range (2^K)).erase d, if m=n then K else val2 ((n:ℤ)-m)) -
      (prodAbs (2^K) center).factorization 2 =
      if d=n then 0 else K-val2 ((n:ℤ)-d) := by
  rw [kept_exponents K n center d hn hc hd, Nat.add_sub_cancel_left]

/-- Packet crossing bits imply every arithmetic premise used by the point
identity. Both the tile representative and its real column lie on the grid. -/
theorem packet_geometry {a i x tile j : ℕ} {k : ℤ} (hi : i < a) (hx : x < 2^a)
    (htile : tile < 2^(i+1)) (hcol : tile+2^(i+1)*j < 2^a)
    (hbit : x / 2^i % 2 = tile / 2^i % 2) :
    let t : ℤ := 2^i*(2*k+1)
    let d : ℤ := (tile:ℤ)-x
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧ d+2^(i+1)*(j:ℤ) ∈ S := by
  dsimp only
  rw [show (2:ℤ)^i*(2*k+1) - ((tile:ℤ)-x) = 2^i*(2*k+1)-tile+x by ring]
  obtain ⟨hne,hv⟩ := crossing_valuation (k := k) hbit
  refine ⟨hne,hv,?_,?_⟩ <;> rw [Finset.mem_Ico]
  all_goals
    have hL : (tile:ℤ)+2^(i+1)*(j:ℤ) < 2^a := by exact_mod_cast hcol
    have hX : (x:ℤ) < 2^a := by exact_mod_cast hx
    have hT : (tile:ℤ) < 2^a := by
      exact_mod_cast htile.trans_le (Nat.pow_le_pow_right (by decide : 0<2) hi)
    constructor <;> linarith [show (0:ℤ) ≤ 2^(i+1)*(j:ℤ) by positivity]

/-- Shift the complete signed grid before reducing coefficients. Clearing the
actual integer derivative gives the product with exactly one factor erased.
The result works for a polynomial argument and for nilpotent elements. -/
theorem lifted_grid_product (K n center d : ℕ) (hn : n < 2^K) (hc : center < 2^K)
    (hd : d < 2^K) (z invOdd : R) :
    let S := range (2^K)
    let q := fun m : ℕ => (m:ℤ)-center
    let den := ∏ m ∈ S.erase center, ((center:ℤ)-m)
    (oddPart den : R) * invOdd = 1 →
    (den : R) * value (S.image q) K (q n) (q d) z invOdd =
      ∏ m ∈ S.erase d, ((((n:ℤ)-m : ℤ):R) + (2:R)^K*z) := by
  classical
  dsimp only
  intro hinv
  let S := range (2^K)
  let den : ℤ := ∏ m ∈ S.erase center, ((center:ℤ)-m)
  apply kernel_lift K n center d S den z invOdd (fun m hm => mem_range.mp hm) hn hinv
  have h : den.natAbs = prodAbs (2^K) center := map_prod Int.natAbsHom _ _
  simpa only [val2,h] using kept_exponents K n center d hn hc hd

end ModeCount.Normalized
