import ModeCount.OddPart
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

namespace ModeCount.SourceEntry

private theorem diff_self (n : ℕ) : Nat.ldiff n n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp

private theorem complementary (m : ℤ) : Int.land m (-m-1) = 0 := by
  cases m with
  | ofNat n =>
    rw [show -(Int.ofNat n)-1=Int.negSucc n by change -(n:ℤ)-1 = -((n:ℤ)+1); omega]
    simp [Int.land,diff_self]
  | negSucc n =>
    rw [show -(Int.negSucc n)-1=Int.ofNat n by change -(-((n:ℤ)+1))-1 = (n:ℤ); omega]
    simp [Int.land,diff_self]

private theorem masked_odd (m : ℤ) : Int.land (2*m+1) (-(2*m+1)) = 1 := by
  rw [show -(2*m+1)=Int.bit true (-m-1) by simp [Int.bit]; omega]
  change Int.land (Int.bit true m) (Int.bit true (-m-1)) = 1
  rw [Int.land_bit,complementary]; decide

private theorem masked_shift (e : ℕ) (m : ℤ) :
    Int.land (2^e*(2*m+1)) (-(2^e*(2*m+1))) = 2^e := by
  induction e with
  | zero => simpa using masked_odd m
  | succ e ih =>
    let x := (2:ℤ)^e*(2*m+1)
    have pos : (2:ℤ)^(e+1)*(2*m+1) = Int.bit false x := by simp [Int.bit,x,pow_succ]; ring
    have neg : -((2:ℤ)^(e+1)*(2*m+1)) = Int.bit false (-x) := by simp [Int.bit,x,pow_succ]; ring
    rw [neg,pos,Int.land_bit]
    change 2*Int.land x (-x)=_
    rw [show Int.land x (-x) = 2^e from ih,pow_succ]; ring

/-- Exact semantics of (abs(d) & -abs(d)).bit_length()-1 for a nonzero
Python integer. The AND uses signed, infinite two's-complement operands. -/
theorem valuation_read (d : ℤ) (hd : d≠0) :
    (Int.land (d.natAbs:ℤ) (-(d.natAbs:ℤ))).natAbs.size-1 = val2 d := by
  let a : ℤ := d.natAbs
  have ha : a≠0 := by simpa [a] using hd
  have hv : val2 a = val2 d := rfl
  obtain ⟨m,hm⟩ := odd_oddPart ha
  have eq : a=2^(val2 d)*(2*m+1) := by simpa [hv,hm] using eq_pow_mul_oddPart a
  change (Int.land a (-a)).natAbs.size-1 = _
  rw [eq,masked_shift]
  simp [Int.natAbs_pow,Nat.size_pow]

end ModeCount.SourceEntry
