import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.NormNum

namespace ModeCount

/-! ### Odd parts -/

/-- `v₂(d)` and the odd part of a nonzero integer. -/
def val2 (d : ℤ) : ℕ := d.natAbs.factorization 2

def oddPart (d : ℤ) : ℤ := d / 2 ^ val2 d

theorem pow_val2_dvd (d : ℤ) : (2 : ℤ) ^ val2 d ∣ d := by
  have := Nat.ordProj_dvd d.natAbs 2
  exact Int.natAbs_dvd_natAbs.1 (by simpa [val2] using this)

theorem eq_pow_mul_oddPart (d : ℤ) : d = 2 ^ val2 d * oddPart d := by
  rw [oddPart, Int.mul_ediv_cancel' (pow_val2_dvd d)]

theorem odd_oddPart {d : ℤ} (hd : d ≠ 0) : Odd (oddPart d) := by
  have hco := Nat.coprime_ordCompl Nat.prime_two (Int.natAbs_ne_zero.2 hd)
  have habs : (oddPart d).natAbs = ordCompl[2] d.natAbs := by
    rw [oddPart, Int.natAbs_ediv_of_dvd (pow_val2_dvd d)]; simp [val2]
  rw [← Int.natAbs_odd, habs]
  exact Nat.coprime_two_left.1 hco

theorem val2_lt {d : ℤ} {K : ℕ} (hd : d ≠ 0) (hK : d.natAbs < 2 ^ K) : val2 d < K := by
  have h := Nat.le_of_dvd (Int.natAbs_pos.2 hd) (Nat.ordProj_dvd d.natAbs 2)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h hK)

end ModeCount
