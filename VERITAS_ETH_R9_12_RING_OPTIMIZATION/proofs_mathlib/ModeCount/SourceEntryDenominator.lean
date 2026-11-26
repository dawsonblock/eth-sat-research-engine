import ModeCount.SourceEntryGrid
import ModeCount.SourceEntryValuation
import ModeCount.RawDeformation

namespace ModeCount.SourceEntry
open Finset Creation Hermite

/-- The signed integer computed by Kernel.__init__ before modular inversion. -/
def denominator (L : ℕ) : ℤ :=
  (if ((L-1) &&& 1)≠0 then -1 else 1) * L.factorial * (L-1).factorial

theorem denominator_eq (a : ℕ) : denominator (2^a) =
    ∏ j ∈ (range (2^(a+1))).erase (2^a), (((2^a : ℕ):ℤ)-j) := by
  rw [pow_succ, mul_comm (2^a) 2, center_derivative _ (Nat.two_pow_pos a)]
  simp [denominator,neg_one_pow_eq_ite,even_iff_two_dvd,Nat.dvd_iff_mod_eq_zero]

/-- The canonical integer inverse specified by Python's modular pow
with exponent -1. The valuation expression uses the signed low-bit mask. -/
noncomputable def denominatorWord (a p : ℕ) : ℕ :=
  let d := denominator (2^a)
  let v := (Int.land (d.natAbs:ℤ) (-(d.natAbs:ℤ))).natAbs.size-1
  ((↑(d / 2^v) : ZMod (2^p))⁻¹).val

/-- For every normalized root grid, the initialization gives precisely the
manuscript odd inverse in the creation residue ring, including its sign. -/
theorem denominatorWord_eq (a p : ℕ) :
    reduceScalar p (denominatorWord a p : twoIntegral) =
      reduceScalar p (oddInverse (a+1) (2^a)) := by
  let d := denominator (2^a)
  have hd : d≠0 := by
    dsimp [d, denominator]
    split_ifs <;> simp [Nat.factorial_ne_zero]
  have odd := odd_oddPart hd
  have unit : IsUnit (oddPart d : ZMod (2^p)) := by
    simpa using (oddUnits_zmod p (oddPart d) odd (0 : ZMod (2^p)))
  let inverse := ((oddPart d : ZMod (2^p))⁻¹)
  have rep : denominatorWord a p = inverse.val := by
    unfold denominatorWord
    change (((d / 2^((Int.land (d.natAbs:ℤ) (-(d.natAbs:ℤ))).natAbs.size-1) : ℤ) : ZMod (2^p))⁻¹).val
        = inverse.val
    rw [valuation_read d hd]; rfl
  rw [rep]
  apply zmod_represents p (inverse.val:ℤ) 1 (oddPart d) odd
  · let der := ∏ j ∈ (range (2^(a+1))).erase (2^a), (((2^a:ℕ):ℤ)-j)
    have eq : d=der := denominator_eq a
    change (↑(oddPart der) : ℚ)⁻¹ = _
    rw [← eq]; simp
  · simp only [Int.cast_natCast,Int.cast_one,ZMod.natCast_zmod_val]
    exact ZMod.inv_mul_of_unit (oddPart d : ZMod (2^p)) unit

end ModeCount.SourceEntry
