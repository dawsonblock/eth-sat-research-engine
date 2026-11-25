import ModeCount.PythonScheduleExpressions
import ModeCount.Schedule
import ModeCount.ParentFromChildren

namespace ModeCount.NaturalKernel.Source
open Finset

theorem width_correct (lam d : ℕ) : level_width.eval ![lam,d] = uSched lam d := by
  change (lam >>> 17) >>> d = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rfl

/-- The bounded-depth loop in Schedule.at retains every nonzero summand. -/
theorem exponent_correct (lam d : ℕ) :
    2 * ∑ j ∈ range (min (d+1) lam.size), level_width.eval ![lam,j] = aSched lam d := by
  simp only [width_correct]
  have eq : ∑ j ∈ range (min (d+1) lam.size), uSched lam j =
      ∑ j ∈ range (d+1), uSched lam j := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro j hj hnot
    simp only [mem_range] at hj hnot
    have h : lam.size ≤ j := by omega
    have lt := (Nat.lt_size_self lam).trans_le (Nat.pow_le_pow_right (by decide : 0<2) h)
    apply Nat.div_eq_of_lt
    exact lt.trans_le (Nat.le_mul_of_pos_left _ (by decide : 0<131072))
  rw [eq,sum_range_succ]
  simp [aSched,aPrev,Nat.mul_add]

theorem height_correct (M u : ℕ) (hu : 0<u) :
    jet_height.eval ![M,u] = Creation.height M u := by
  change (3*M+(u-1))/u = (3*M+u-1)/u
  congr 1; omega

theorem order_correct (h u : ℕ) (t : ℚ) :
    jet_order.eval ![h,u,(padicValRat 2 t).toNat] = Hermite.taper u h t := by rfl

theorem precision_correct (M a u p : ℕ) (t : ℚ) (hi : (padicValRat 2 t).toNat≤a) :
    jet_precision.eval ![p,Creation.height M u,2^a,(padicValRat 2 t).toNat,M,a] =
      Creation.nodePrecision M a u p t := by
  change p+8*Creation.height M u*((2^a) >>> (padicValRat 2 t).toNat)+8*M*(a+1)=_
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_div hi (by decide : 0<2)]
  simp [Creation.nodePrecision,Hermite.allowance,Nat.add_assoc]

end ModeCount.NaturalKernel.Source
