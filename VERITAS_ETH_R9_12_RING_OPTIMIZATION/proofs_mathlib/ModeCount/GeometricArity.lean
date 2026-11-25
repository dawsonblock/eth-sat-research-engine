import ModeCount.CallArity
import ModeCount.TotalCost

namespace ModeCount.Creation
open Real Polynomial Hermite

/-- The number of requested child values, with its interpolation and group
overhead absorbed into a uniform polynomial prefactor. The exponent decays
geometrically with depth. -/
theorem geometric_child_calls (C : ℕ) (hc : 1≤C) :
    ∃ limit : ℕ, ∀ lam ≥ limit, ∀ {ell s : ℕ} {f : ℤ[X]} (mf : f.Monic) (pos : 0<f.natDegree)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree=4*lam) (hell : 0<ell)
    {T : Input (integralPolynomial f) ell} (R : Request T (4*lam))
    (ra : R.a=aSched lam T.depth) (ru : R.u=uSched lam T.depth)
    (reach : Reachable C s lam T) (hs : 0<s) (hi : s ≤ 2^lam) (active : leafLimit s lam<T.wires),
    ((compileRequest mf pos irr degree hell R).childCalls : ℝ) ≤
      (2:ℝ)^(8*lam) * exp ((128*π*√34) * (2^10*C*s/√lam) * (√2/8)^T.depth) := by
  obtain ⟨limit,arity⟩ := reachable_child_calls C hc
  refine ⟨max (max limit C) 8,?_⟩
  intro lam hl ell s f mf pos irr deg hell T R ra ru reach hs hi active
  have hl8 : 8≤lam := by omega
  have hm := (reachable_bounds reach).1
  have base := arity lam (by omega) mf pos irr deg hell R ra ru reach hs active (by omega)
  have ha := aSched_le lam T.depth
  have hlen : 2^(R.a+1)≤2^(lam+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have cap : C≤2^lam := by have := Nat.lt_two_pow_self (n:=lam); omega
  have size : T.wires≤2^(lam+lam) := by
    rw [pow_add]
    exact ((Nat.le_mul_of_pos_right _ (by positivity : 0<8^T.depth)).trans hm).trans (Nat.mul_le_mul cap hi)
  have grid : T.wires*(2^(R.a+1)-1)+1 ≤ 2^(lam+lam+(lam+1)+1) := by
    have b := Nat.mul_le_mul size ((Nat.sub_le _ 1).trans hlen)
    rw [←pow_add] at b
    exact (Nat.succ_le_succ b).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have pref : 2^(R.a+1)*(T.wires*(2^(R.a+1)-1)+1)*64 ≤ 2^(8*lam) := by
    have b := Nat.mul_le_mul_right 64 (Nat.mul_le_mul hlen grid)
    rw [show (64:ℕ)=2^6 by decide,←pow_add,←pow_add] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have geo := depth_exponent (C:=(C:ℝ)) (s:=(s:ℝ)) (by omega : 0<lam)
    (ru ▸ R.positive) (show (T.wires:ℝ)*8^T.depth≤(C:ℝ)*s by exact_mod_cast hm)
  rw [←ru] at geo
  apply base.trans
  apply mul_le_mul (by exact_mod_cast pref) _ (exp_pos _).le (by positivity)
  apply exp_le_exp.mpr
  calc 128*π*√34*T.wires/√R.u = (128*π*√34)*(T.wires/√R.u) := by ring
       _ ≤ _ := by rw [mul_assoc (128*π*√34)]; exact mul_le_mul_of_nonneg_left geo (by positivity)

end ModeCount.Creation
