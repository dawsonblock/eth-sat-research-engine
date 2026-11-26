import Mathlib.Tactic

namespace ModeCount.SparseParityLift
open Finset Polynomial
open scoped Polynomial

variable {R : Type*} [CommRing R]

def binomialSum (a k : ℕ) (x : R) : R :=
  ∑ j ∈ range k, ((a+j).choose j : R)*x^j

private theorem step (a k : ℕ) (x : R) :
    (1-x)*binomialSum (a+1) (k+1) x =
      binomialSum a (k+1) x - (((a+1+k).choose k : ℕ):R)*x^(k+1) := by
  induction k with
  | zero => simp [binomialSum]
  | succ k ih =>
    have next (i : ℕ) : binomialSum i (k+1+1) x =
        binomialSum i (k+1) x+((i+(k+1)).choose (k+1):R)*x^(k+1) := sum_range_succ _ _
    rw [next,next,mul_add,ih]
    have pascal : ((a+1+(k+1)).choose (k+1):R) =
        ((a+1+k).choose k:R)+((a+(k+1)).choose (k+1):R) := by
      rw [show a+1+(k+1)=(a+1+k)+1 by omega,Nat.choose_succ_succ',Nat.cast_add]
      rw [show a+(k+1)=a+1+k by omega]
    rw [pascal,pow_succ x (k+1)]
    ring

theorem inverse_prefix (a k : ℕ) (x : R) (nilp : x^(k+1)=0) :
    (1-x)^(a+1)*binomialSum a (k+1) x=1 := by
  induction a with
  | zero =>
    simp only [zero_add,pow_one,binomialSum,Nat.choose_self,Nat.cast_one,one_mul]
    have g := geom_sum_mul x (k+1)
    rw [nilp] at g
    linear_combination -g
  | succ a ih =>
    rw [pow_succ,mul_assoc,step,nilp,mul_zero,sub_zero,ih]

/-- The finite binomial polynomial computed before division by Y²-Y. -/
def indicator (ell : ℕ) (x : R) := (1-x)^ell*binomialSum (ell-1) ell x

theorem parity (k : ℕ) (y : ℤ) :
    indicator (k+1) (y : ZMod (2^(k+1))) = if Even y then 1 else 0 := by
  let A := ZMod (2^(k+1))
  have zeroPower : (2:A)^(k+1)=0 := by exact_mod_cast ZMod.natCast_self (2^(k+1))
  by_cases he : Even y
  · obtain ⟨b,hb⟩ := he
    rw [if_pos (show Even y from ⟨b,hb⟩)]
    apply inverse_prefix
    have cast : (y:A)=2*(b:A) := by
      simpa only [map_mul,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom A) (show y = 2*b by omega)
    rw [cast,mul_pow,zeroPower,zero_mul]
  · rw [if_neg he]
    have odd : Odd y := Int.not_even_iff_odd.mp he
    obtain ⟨b,hb⟩ := odd
    have cast : (1:A)-y=2*(-(b:A)) := by
      simpa only [map_sub,map_mul,map_neg,map_ofNat,map_one,Int.coe_castRingHom] using congrArg (Int.castRingHom A) (show 1-y = 2*(-b) by omega)
    simp [indicator,cast,mul_pow,zeroPower]

end ModeCount.SparseParityLift
