import ModeCount.SparseParameter
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ModeCount.SparseTreeGrowth
open SparseParameter
noncomputable section

/-- Remaining capacity after d decisions, of which b used the right branch. -/
def capacity (Q : ℕ) (D R d b : ℕ) : ℝ := (1+(Q:ℝ)⁻¹)^(D-d)*(Q:ℝ)^(R-b)

theorem one_le_capacity {Q : ℕ} (pos : 1≤Q) (D R d b : ℕ) : 1≤capacity Q D R d b := by
  have one : (1:ℝ)≤Q := by exact_mod_cast pos
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity : (0:ℝ)≤(Q:ℝ)⁻¹))) (one_le_pow₀ one)

theorem fork_capacity {Q D R d b : ℕ} (pos : 1≤Q) (depth : d<D) (rights : b<R) :
    capacity Q D R (d+1) b + capacity Q D R (d+1) (b+1) = capacity Q D R d b := by
  let x : ℝ := (Q:ℝ)
  have nz : x≠0 := by dsimp [x]; exact_mod_cast (show Q≠0 by omega)
  let remD := D-(d+1)
  let remR := R-(b+1)
  change (1+x⁻¹)^remD*x^(R-b)+(1+x⁻¹)^remD*x^remR=(1+x⁻¹)^(D-d)*x^(R-b)
  have e : D-d=remD+1 := by dsimp [remD]; omega
  have f : R-b=remR+1 := by dsimp [remR]; omega
  rw [e,f,pow_succ,pow_succ]
  field_simp

/-- Integer-power form of the exponential bound, retaining exact rounding at
the paper's dyadic stopping test. -/
theorem amplify {C G M h num den n L : ℕ}
    (cpos : 0<C) (gpos : 0<G) (mpos : 0<M)
    (bits : 4*(C*M)≤2^h) (stops : G*h*den≤M*num)
    (tree : (L:ℝ)≤capacity (C*M) (C*n) (G*n/M) 0 0) : L^den≤2^(num*n) := by
  let Q := C*M
  let R := G*n/M
  let x : ℝ := Q
  let y : ℝ := 1+x⁻¹
  have qpos : 0<Q := Nat.mul_pos cpos mpos
  have xone : (1:ℝ)≤x := by dsimp [x]; exact_mod_cast (show 1≤Q from qpos)
  have yp : 0≤y := by dsimp [y,x]; positivity
  have root : (L:ℝ)≤y^(C*n)*x^R := by simpa [capacity,x,y,Q,R] using tree
  have base : y^Q≤4 := (Real.one_add_inv_pow_le_exp (n:=Q)).trans (Real.exp_one_lt_three.le.trans (by norm_num))
  have expo : R*M≤G*n := Nat.div_mul_le_self ..
  have upper : (L:ℝ)^M≤(4*x)^(G*n) := calc
    _ ≤ (y^(C*n)*x^R)^M := pow_le_pow_left₀ (by positivity) root _
    _ = (y^Q)^n*x^(R*M) := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]; congr 2 <;> dsimp [Q] <;> ring
    _ ≤ (4:ℝ)^n*x^(G*n) := mul_le_mul (pow_le_pow_left₀ (pow_nonneg yp _) base _)
      (pow_le_pow_right₀ xone expo) (by positivity) (by positivity)
    _ ≤ (4*x)^(G*n) := by
      rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ gpos)
  have up : L^M ≤ (4*Q)^(G*n) := by dsimp [x] at upper; exact_mod_cast upper
  have powered := Nat.pow_le_pow_left (up.trans (Nat.pow_le_pow_left bits _)) den
  apply (Nat.pow_le_pow_iff_left mpos.ne').mp
  calc
    (L^den)^M = (L^M)^den := by simp only [←pow_mul,Nat.mul_comm]
    _ ≤ ((2^h)^(G*n))^den := powered
    _ ≤ (2^(num*n))^M := by
      simp only [←pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      simpa [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul_right n stops

end
end ModeCount.SparseTreeGrowth
