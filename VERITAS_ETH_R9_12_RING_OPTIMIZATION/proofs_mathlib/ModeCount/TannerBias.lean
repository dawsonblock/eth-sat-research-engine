import ModeCount.TannerWalsh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace ModeCount.TannerBias
open Finset TannerWalsh Real
open scoped Classical
noncomputable section
variable {l d : ℕ}

private theorem chi_sign (b x : Word l) : chi b x=1 ∨ chi b x= -1 := by
  have square : (chi b x)^2=1 := by
    rw [pow_two,←translate]
    simp [TannerWalsh.xor,chi,sign]
  rcases mul_eq_zero.mp (show (chi b x-1)*(chi b x+1)=0 by nlinarith) with h|h <;> omega

theorem mean_zero (b : Word l) (hb : b≠zero l) : ∑ x : Word l,chi b x=0 := by
  have eq := orthogonal b (zero l)
  rw [if_neg hb] at eq
  have symm (x : Word l) : chi x b=chi b x := by
    unfold chi
    apply prod_congr rfl
    intro i _
    simp [sign,Bool.and_comm]
  simpa [chi,sign,zero] using (show ∑ x : Word l,chi b x*chi x (zero l)=0 from
    by simpa only [←symm] using eq)

private theorem exp_one (b : Word l) (hb : b≠zero l) (t : ℝ) :
    ∑ x : Word l, exp (t*chi b x) = 2^l*cosh t := by
  have term (x : Word l) : exp (t*chi b x) = cosh t + (chi b x:ℝ)*sinh t := by
    rcases chi_sign b x with hx|hx
    · simp [hx,Real.cosh_add_sinh]
    · simpa [hx,sub_eq_add_neg] using (Real.cosh_sub_sinh t).symm
  simp only [term,sum_add_distrib,←sum_mul]
  have h : ∑ x : Word l,(chi b x:ℝ)=0 := by exact_mod_cast mean_zero b hb
  simp [h,Word]

private theorem mgf (b : Word l) (hb : b≠zero l) (t : ℝ) :
    ∑ s : Fin d → Word l,exp (t*eigen s b) ≤
      (2^l:ℝ)^d * exp (d*(t^2/2)) := by
  have fact (s : Fin d → Word l) : exp (t*eigen s b) = ∏ j,exp (t*chi b (s j)) := by
    simp [eigen,mul_sum,Real.exp_sum]
  rw [sum_congr rfl (fun s _ => fact s),←Fintype.prod_sum (f:=fun (_ : Fin d) (x : Word l) => exp (t*chi b x))]
  simp only [exp_one b hb,prod_const,card_univ,Fintype.card_fin,mul_pow]
  rw [Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le
    (Real.cosh_le_exp_half_sq _) _) (by positivity)

private def energy (b : Word l) (s : Fin d → Word l) (t : ℝ) :=
  exp (t*eigen s b) + exp ((-t)*eigen s b)

private theorem energy_bound (t : ℝ) :
    ∑ s : Fin d → Word l,∑ b∈univ.erase (zero l),energy b s t ≤
      (2^l:ℝ)^d*(2*2^l)*exp (d*(t^2/2)) := by
  rw [sum_comm]
  let cap := (2^l:ℝ)^d * exp (d*(t^2/2))
  have per (b : Word l) (h : b∈univ.erase (zero l)) :
      ∑ s : Fin d → Word l,energy b s t ≤ 2*cap := by
    simp only [energy,sum_add_distrib,two_mul]
    exact add_le_add (mgf b (mem_erase.mp h).1 t) (by simpa [cap] using mgf (d:=d) b (mem_erase.mp h).1 (-t))
  have sum := sum_le_sum per
  have count : (univ.erase (zero l)).card ≤ 2^l := by
    simpa [Word] using card_le_card (erase_subset (zero l) (univ : Finset (Word l)))
  have bound := mul_le_mul_of_nonneg_right (show ((univ.erase (zero l)).card:ℝ) ≤ 2^l by exact_mod_cast count)
    (by positivity : (0:ℝ) ≤ 2*((2^l:ℝ)^d*exp (d*(t^2/2))))
  simp only [sum_const,nsmul_eq_mul,cap] at sum
  linarith only [sum,bound]

/-- A finite exponential moment argument for the shift search, over all port
tuples with replacement. No independence assumption is supplied by the caller. -/
theorem exists_biased (l d L : ℕ) (hL : 0<L)
    (room : 2*(2:ℝ)^l < exp (d/(8*(L:ℝ)^2))) :
    ∃ s : Fin d → Word l,Biased s L := by
  let t : ℝ := 1/(2*L)
  have pos : (0:ℝ)<L := by exact_mod_cast hL
  have ht : 0<t := by dsimp [t]; positivity
  by_contra! fail
  have lower (s : Fin d → Word l) : exp (t*(d/(2*L))) ≤ ∑ b∈univ.erase (zero l),energy b s t := by
    have neg := fail s
    simp only [Biased,not_forall,not_le] at neg
    obtain ⟨b,hb,large⟩ := neg
    have strict : (d:ℝ)<2*L*|(eigen s b:ℝ)| := by exact_mod_cast large
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<2*L)).mpr (by linarith : (d:ℝ) < |((eigen s b):ℝ)| * (2*L))
    have point := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh.le ht.le)
    have val : exp (t*|(eigen s b:ℝ)|) ≤ energy b s t := by
      unfold energy
      rcases le_total 0 (eigen s b:ℝ) with h|h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-t)*eigen s b)]
      · rw [abs_of_nonpos h,mul_neg,neg_mul]; linarith [Real.exp_pos (t*eigen s b)]
    exact (point.trans val).trans (single_le_sum (f:=fun b => energy b s t)
      (by intros; unfold energy; positivity) (mem_erase.mpr ⟨hb,mem_univ _⟩))
  have all := (sum_le_sum (s:=univ) (fun s _ => lower s)).trans (energy_bound (d:=d) (l:=l) t)
  have sz : (0:ℝ)<(2^l:ℝ)^d := by positivity
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Word,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at all
  have cancel : exp (t*(d/(2*L))) ≤ (2*2^l)*exp (d*(t^2/2)) := by
    apply le_of_mul_le_mul_left _ sz
    simpa only [mul_assoc] using all
  have small := mul_lt_mul_of_pos_right room (Real.exp_pos (d*(t^2/2)))
  rw [←Real.exp_add] at small
  have exponent : (d:ℝ)/(8*(L:ℝ)^2)+d*(t^2/2)=t*(d/(2*L)) := by
    dsimp [t]; field_simp; ring
  linarith only [small,congrArg exp exponent,cancel]

theorem paper_shifts (l B mu : ℕ) (hb : 0<B) (hm : 0 < mu) (size : l ≤ mu+1) :
    ∃ s : Fin (320000*B^2*mu^3) → Word l,Biased s (100*B*mu) := by
  apply exists_biased _ _ _ (by positivity)
  push_cast
  have exponent : (320000*(B:ℝ)^2*mu^3)/(8*(100*B*mu)^2)=4*mu := by
    field_simp; ring
  rw [exponent]
  have lt : (2:ℝ)<exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ)≠0)]
  have small : (l+1:ℕ) ≤ 4*mu := by omega
  calc
    2*2^l = (2:ℝ)^(l+1) := by ring
    _ ≤ (2:ℝ)^(4*mu) := pow_le_pow_right₀ (by norm_num) small
    _ < (exp 1)^(4*mu) := pow_lt_pow_left₀ lt (by norm_num) (by positivity)
    _ = exp (4*mu) := by rw [←Real.exp_nat_mul]; push_cast; ring_nf

end
end ModeCount.TannerBias
