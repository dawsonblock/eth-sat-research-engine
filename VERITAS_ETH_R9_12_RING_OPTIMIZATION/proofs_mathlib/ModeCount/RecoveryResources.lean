import ModeCount.WordRecovery

namespace ModeCount.Creation
open Hermite Finset
open scoped Polynomial

/-- A single pre-sampling width suffices for every node, including the
largest permitted denominator loss. -/
theorem recoveryGuard_bound (M a u : ℕ) (hu : u≤a) (hm : u≤M) :
    recoveryGuard M a u ≤ 6*height M u*2^a+4*M*(a+1) := by
  apply Finset.sup_le
  intro i hi
  have il := mem_range.mp hi
  have eq : u-i+(a-u)=a-i := by omega
  have hh : height M u * (u-i) ≤ 4*M := by
    have h := Nat.mul_le_mul_left (height M u) (Nat.sub_le u i)
    have h' : height M u*u ≤ 3*M+u-1 := Nat.div_mul_le_self _ _
    omega
  have bound := guard_le (height M u) M (u-i) (a-u) a hh (by omega)
  rw [eq] at bound
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le a i))) _)

/-- For one coordinate this counts every contribution accepted by the zip of
the recovered polynomial and its node weights, including numerical zeroes. -/
theorem recoveryTerms_count {F : twoIntegral[X]} (monic : F.Monic) (ell M a u p : ℕ)
    (hm : u≤M)
    (polys : ∀ t ∈ grid (a+1) (2^a), 0<taper u (height M u) t →
      (Working F ell (nodePrecision M a u p t))[X]) (v b : ℕ) :
    (recoveryTerms monic ell M a u p polys v b).length ≤ 2^(a+1)*(4*M) := by
  have card : (grid (a+1) (2^a)).card ≤ 2^(a+1) := by
    unfold grid
    exact card_image_le.trans (card_le_card (erase_subset _ _) |>.trans_eq (card_range _))
  have cap : height M u * u ≤ 3*M+u-1 := Nat.div_mul_le_self _ _
  calc (recoveryTerms monic ell M a u p polys v b).length =
        ∑ t ∈ grid (a+1) (2^a), taper u (height M u) t := by
          simp [recoveryTerms,List.length_flatMap,Function.comp_def]
       _ ≤ ∑ _t ∈ grid (a+1) (2^a), 4*M := by
          apply sum_le_sum
          intro t _
          have h := Nat.mul_le_mul_left (height M u) (Nat.sub_le u (padicValRat 2 t).toNat)
          unfold taper
          omega
       _ ≤ 2^(a+1)*(4*M) := by simpa using Nat.mul_le_mul_right (4*M) card

/-- Bound the intermediate before the final mask. The incoming coefficient
may have more bits than the accumulator. Its low bits are selected first. -/
theorem wordUpdate_intermediate (width old scaled value : ℕ)
    (ho : old<2^width) (hs : scaled<2^width) :
    old+scaled*(value &&& (2^width-1)) < 2^(2*width) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, two_mul, pow_add]
  let m := 2^width
  have hv : value % m < m := Nat.mod_lt _ (Nat.two_pow_pos width)
  have hmul := Nat.mul_le_mul (show scaled ≤ m from hs.le) (show value%m ≤ m-1 by omega)
  have pos : 0 < m := Nat.two_pow_pos width
  change old+scaled*(value%m) < m*m
  have eq : m=m-1+1 := by omega
  calc old+scaled*(value%m) < m+m*(m-1) := Nat.add_lt_add_of_lt_of_le ho hmul
       _ = m*m := by
         conv_rhs => arg 2; rw [eq]
         ring

end ModeCount.Creation
