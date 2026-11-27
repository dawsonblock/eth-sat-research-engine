import ModeCount.SparseSourceGroups
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

namespace ModeCount.SparseGroupedNetwork
open Finset Real SparseGroupedWords
open scoped Classical

private theorem roundedWidth (m : ℕ) (hm : 0 < m) : 2^(ResultLoop.wires m) ≤ 2*m := by
  unfold ResultLoop.wires
  cases hs : (m-1).size with
  | zero => simp; omega
  | succ w =>
    have h : w < (m-1).size := by omega
    have le := Nat.lt_size.mp h
    rw [pow_succ]; omega

private theorem choose_bound (n d : ℕ) (Q : ℝ) (hq : 0<Q) :
    (n.choose d : ℝ) ≤ Q^d * exp ((n:ℝ)/Q) := by
  apply (Nat.choose_le_pow_div d n).trans
  have h := mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp ((n:ℝ)/Q) (by positivity : 0≤(n:ℝ)/Q) d)
    (pow_nonneg hq.le d)
  convert h using 1
  rw [div_pow]
  field_simp

/-- M is the exact number of binary wires created by the grouped constructor.
Rounding costs at most one wire per block. The product of the binomials is
bounded simultaneously, so a sparse block never pays log(total incidences). -/
theorem grouped_wires {G H : Type} [Fintype G] [Fintype H] (size : G×H → ℕ)
    (d : Degrees size) (K e : ℕ) (inc : ∑ b, size b ≤ K*2^e)
    (retained : ∑ b, (d b).val ≤ K) :
    Fintype.card (Wire d) ≤ Fintype.card (G×H) + (e+2)*K := by
  classical
  let Q : ℝ := 2^e
  have qpos : 0<Q := by dsimp [Q]; positivity
  have qone : 1≤Q := one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))
  have inc' : (∑ b, (size b:ℝ))/Q ≤ K := by
    rw [div_le_iff₀ qpos]; dsimp [Q]; exact_mod_cast inc
  have productBound : (∏ b, ((size b).choose (d b).val : ℝ)) ≤ 2^((e+2)*K) := by
    calc _ ≤ ∏ b, Q^(d b).val * exp ((size b:ℝ)/Q) :=
            prod_le_prod₀ (by intros; positivity) (fun b _ => choose_bound _ _ _ qpos)
         _ = Q^(∑ b, (d b).val) * exp ((∑ b, (size b:ℝ))/Q) := by
            rw [prod_mul_distrib,prod_pow_eq_pow_sum,←exp_sum,sum_div]
         _ ≤ Q^K * exp (K:ℝ) := mul_le_mul
            (pow_le_pow_right₀ qone retained) (exp_le_exp.mpr inc') (by positivity) (by positivity)
         _ ≤ Q^K * (4:ℝ)^K := by
            rw [show exp (K:ℝ) = (exp 1)^K by simp]
            gcongr; linarith [exp_one_lt_three]
         _ = _ := by dsimp [Q]; rw [←mul_pow, pow_mul, pow_add]; norm_num
  have rounded : (2:ℕ) ^ (∑ b, ResultLoop.wires ((size b).choose (d b).val)) ≤
      (2:ℕ)^Fintype.card (G×H) * ∏ b, (size b).choose (d b).val := by
    rw [←prod_pow_eq_pow_sum, ←card_univ, ←prod_const, ←prod_mul_distrib]
    exact Finset.prod_le_prod fun b _ => roundedWidth _ (Nat.choose_pos (Nat.le_of_lt_succ (d b).isLt))
  change Fintype.card ((b : G×H) × Fin (ResultLoop.wires ((size b).choose (d b).val))) ≤ _
  simp only [Fintype.card_sigma,Fintype.card_fin]
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  exact rounded.trans (Nat.mul_le_mul_left _ (by exact_mod_cast productBound))

private theorem parts_sq (n : ℕ) (hn : 20≤n) : SparseSourceGroups.parts n ^ 2 ≤ n := by
  let j := SparseSourceGroups.parts n
  obtain ⟨pos,_,earlier⟩ := SparseSourceGroups.first_parts n
  change j^2≤n
  by_cases small : j≤2
  · exact (Nat.pow_le_pow_left small 2).trans (by omega)
  have lt := earlier (j-1) (by omega) (by omega)
  obtain ⟨i,eq⟩ : ∃ i, j=i+3 := ⟨j-3,by omega⟩
  rw [eq] at lt ⊢
  simp only [show i+3-1=i+2 by omega] at lt
  nlinarith [Nat.zero_le (i^4),Nat.zero_le (i^3),Nat.zero_le (i^2)]

/-- Explicit uniform family constant at the grouped-network interface. Inputs
are the total incidence bound and the retained degree cap for the branch. -/
theorem uniform_wire_constant (n lam nu k c K : ℕ) (hn : 20≤n) (hnv : 1≤nu)
    (hl : lam≤2^nu) (lower : k*n≤K) (upper : K≤k*(c+2)*n)
    (size : Fin (SparseSourceGroups.parts n) × Fin (SparseSourceGroups.parts n) → ℕ)
    (d : Degrees size) (inc : ∑ b, size b ≤ c*k*n*lam^c) (retained : ∑ b, (d b).val ≤ K) :
    Fintype.card (Wire d) ≤ (1+2*k*(c+2)*(c+1))*(n*nu) := by
  have hinc : ∑ b, size b ≤ K*2^(c+nu*c) := by
    apply inc.trans
    rw [pow_add,pow_mul]
    calc c*k*n*lam^c = (k*n)*(c*lam^c) := by ring
         _ ≤ _ := Nat.mul_le_mul lower (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hl c))
  have h := grouped_wires size d K (c+nu*c) hinc retained
  simp only [Fintype.card_prod,Fintype.card_fin,←pow_two] at h
  have hE : c+nu*c+2 ≤ 2*(c+1)*nu := by nlinarith [Nat.mul_le_mul_left c hnv]
  have hJ := (parts_sq n hn).trans (Nat.le_mul_of_pos_right n hnv)
  calc _ ≤ _ := h
       _ ≤ n*nu + (2*(c+1)*nu)*(k*(c+2)*n) := Nat.add_le_add hJ (Nat.mul_le_mul hE upper)
       _ = _ := by ring

/-- Python floor division has this integer interpretation for positive scale. -/
def selectedConstant (w p ell s : ℤ) : ℤ :=
  max 1 (- (-(max (max w p) ell) / s))

theorem selected_constant_le {w p ell s C : ℤ} (hs : 0<s) (hc : 1≤C)
    (hw : w≤C*s) (hp : p≤C*s) (he : ell≤C*s) :
    selectedConstant w p ell s ≤ C := by
  apply max_le hc
  rw [neg_le, Int.le_ediv_iff_mul_le hs,neg_mul,neg_le_neg_iff]
  exact max_le (max_le hw hp) he

theorem uniform_selected_constant (n lam nu k c K : ℕ) (hn : 20≤n) (hnv : 2≤nu)
    (hl : lam≤2^nu) (lower : k*n≤K) (upper : K≤k*(c+2)*n)
    (size : Fin (SparseSourceGroups.parts n) × Fin (SparseSourceGroups.parts n) → ℕ)
    (d : Degrees size) (inc : ∑ b, size b ≤ c*k*n*lam^c) (retained : ∑ b, (d b).val ≤ K) :
    selectedConstant (Fintype.card (Wire d)) (n+1) (n+1) (n*nu) ≤
      ((1+2*k*(c+2)*(c+1) : ℕ) : ℤ) := by
  let C := 1+2*k*(c+2)*(c+1)
  have hC : 1≤C := by dsimp [C]; omega
  have width := uniform_wire_constant n lam nu k c K hn (by omega) hl lower upper size d inc retained
  have sizeBound : n+1 ≤ C*(n*nu) := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hC)
    nlinarith [Nat.mul_le_mul_left n hnv]
  exact selected_constant_le (by positivity) (by exact_mod_cast hC)
    (by exact_mod_cast width) (by exact_mod_cast sizeBound) (by exact_mod_cast sizeBound)
end ModeCount.SparseGroupedNetwork
