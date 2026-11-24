import ModeCount.HermiteCRT
import Mathlib.Tactic.FieldSimp

namespace ModeCount.Deformation
open Polynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

/-- After cancelling T-d, the common denominator is the product of the
nonzero factors at zero, the derivative of the grid polynomial there. -/
noncomputable def cauchy (S : Finset K) (d : K) : K[X] :=
  C ((∏ v ∈ S.erase 0, -v)⁻¹) * ∏ v ∈ S.erase d, (X - C v)

theorem cauchy_zero (S : Finset K) (h0 : 0 ∈ S) (d : K) :
    (cauchy S d).eval 0 = if d = 0 then 1 else 0 := by
  classical
  simp only [cauchy, eval_mul, eval_C, eval_prod, eval_sub, eval_X, zero_sub]
  split_ifs with h
  · subst d
    exact inv_mul_cancel₀ (prod_ne_zero_iff.mpr fun v hv => neg_ne_zero.mpr (ne_of_mem_erase hv))
  · have hz : (0 : K) ∈ S.erase d := mem_erase.mpr ⟨Ne.symm h, h0⟩
    rw [Finset.prod_eq_zero (f := fun v : K => -v) hz neg_zero, mul_zero]

/-- Restoring the cancelled factor gives the same numerator at every column. -/
theorem restore_factor (S : Finset K) {d : K} (hd : d ∈ S) (T : K) :
    (cauchy S d).eval T * (T-d) =
      (∏ v ∈ S.erase 0, -v)⁻¹ * ∏ v ∈ S, (T-v) := by
  simp only [cauchy, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [mul_assoc, prod_erase_mul _ _ hd]

/-- Finite geometric expansion of the actual evaluated kernel. All divisions
here take place in the lift field before reduction to the precision quotient. -/
theorem geometric_entry (S : Finset K) (d step j T : K) (h0 : d ∈ S)
    (h1 : d+step*j ∈ S) (hden : T-d ≠ 0) (N : ℕ) :
    let c := (cauchy S d).eval T
    let ratio := step/(T-d)
    let W := (cauchy S (d+step*j)).eval T
    W = (∑ b ∈ range N, c * ratio^b * j^b) + W*(ratio*j)^N := by
  dsimp only
  let c := (cauchy S d).eval T
  let W := (cauchy S (d+step*j)).eval T
  let y := step/(T-d)*j
  have h : W * (1-y) = c := by
    apply (mul_left_inj' hden).mp
    change W * (1 - step/(T-d)*j) * (T-d) = c * (T-d)
    rw [mul_assoc, show (1-step/(T-d)*j)*(T-d) = T-(d+step*j) by field_simp; ring]
    exact (restore_factor S h1 T).trans (restore_factor S h0 T).symm
  change W = _ + W*y^N
  have hs : (∑ b ∈ range N, c*(step/(T-d))^b*j^b) = c * ∑ b ∈ range N, y^b := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    simp [y, mul_pow, mul_assoc]
  rw [hs, ← h]
  linear_combination (norm := ring_nf) W * (geom_sum_mul_neg y N).symm

variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]

/-- A wire identity has a packet and a common slot at its row and column ends. -/
noncomputable def wireKernel (S : Finset K) (packet : E → P) (slot : E → K) (x y : E) : K[X] :=
  if packet x = packet y then cauchy S (slot y - slot x) else 0

theorem wireKernel_zero (S : Finset K) (h0 : 0 ∈ S) (packet : E → P) (slot : E → K)
    (hinj : Function.Injective (fun e => (packet e, slot e))) (x y : E) :
    (wireKernel S packet slot x y).eval 0 = if x = y then 1 else 0 := by
  classical
  by_cases hp : packet x = packet y
  · by_cases hxy : x = y
    · subst y; simp [wireKernel, cauchy_zero, h0]
    · have hs : slot y ≠ slot x := fun h => hxy (hinj (Prod.ext hp h.symm))
      simp [wireKernel, hp, cauchy_zero, h0, sub_ne_zero.mpr hs, hxy]
  · have hxy : x ≠ y := fun h => hp (congrArg packet h)
    simp [wireKernel, hp, hxy]

def bit {R : Type*} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

def selector {R : Type*} [Ring R] (b : Bool) (z : R) : R := if b then z else 1-z

/-- The sum over independent row and column port assignments before deformation
restricts to a common assignment at the origin. A and B may couple arbitrary ports. -/
theorem at_origin (S : Finset K) (h0 : 0 ∈ S) (packet : E → P) (slot : E → K)
    (hinj : Function.Injective (fun e => (packet e, slot e)))
    (A B : (E → Bool) → K) :
    (∑ Xb : E → Bool, ∑ Yb : E → Bool, A Yb * B Xb *
      ∏ x, selector (Yb x) (∑ y, (wireKernel S packet slot x y).eval 0 * bit (Xb y))) =
    ∑ Xb : E → Bool, A Xb * B Xb := by
  classical
  apply sum_congr rfl
  intro Xb _
  have pick (x : E) : (∑ y, (wireKernel S packet slot x y).eval 0 * bit (Xb y)) = bit (Xb x) := by
    simp_rw [wireKernel_zero _ h0 _ _ hinj, ite_mul, one_mul, zero_mul]
    simp
  simp_rw [pick]
  rw [sum_eq_single Xb]
  · have h (x : E) : selector (Xb x) (bit (Xb x) : K) = 1 := by cases Xb x <;> simp [selector, bit]
    simp [h]
  · intro Yb _ hne
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    have hz : selector (Yb x) (bit (Xb x) : K) = 0 := by
      cases hY : Yb x <;> cases hX : Xb x <;> simp_all [selector, bit]
    rw [Finset.prod_eq_zero (mem_univ x) hz, mul_zero]
  · simp

#print axioms geometric_entry
#print axioms at_origin
end ModeCount.Deformation
