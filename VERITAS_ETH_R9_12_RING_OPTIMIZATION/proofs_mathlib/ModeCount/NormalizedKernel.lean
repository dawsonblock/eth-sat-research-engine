import ModeCount.OddPart
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ModeCount.Normalized
open Finset
variable {R : Type*} [CommRing R]

/-- The odd parts in a crossing tile differ by its step after removing the
same power of two. All cancellation in this lemma is over the integers. -/
theorem tile_shift (d j : ℤ) (i : ℕ) (hd : d ≠ 0) (hv : val2 d ≤ i) :
    let f := d-2^(i+1)*j
    val2 f = val2 d ∧ oddPart f = oddPart d-2^(i+1-val2 d)*j ∧ f ≠ 0 := by
  dsimp only
  let v := val2 d
  let u := oddPart d - 2^(i+1-v)*j
  have he : d-2^(i+1)*j = 2^v*u := by
    have hpow : (2:ℤ)^v*2^(i+1-v) = 2^(i+1) := by rw [← pow_add]; congr 1; dsimp [v]; omega
    change d - _ = _ * (oddPart d - _)
    rw [mul_sub, ← eq_pow_mul_oddPart d, ← mul_assoc, hpow]
  have hu : Odd u := by
    obtain ⟨k,hk⟩ := odd_oddPart hd
    refine ⟨k-2^(i-v)*j, ?_⟩
    have hs : i+1-v = (i-v)+1 := by dsimp [v]; omega
    simp [u,hk,hs,pow_succ]; ring
  have hu0 : u ≠ 0 := by intro hz; simpa [hz] using hu
  have hval : val2 (2^v*u) = v := by
    have hnd : ¬ 2 ∣ u.natAbs := fun h => (Nat.not_even_iff_odd.mpr hu.natAbs) (even_iff_two_dvd.mpr h)
    simp [val2, Int.natAbs_mul, Nat.factorization_mul (by positivity : (2:ℕ)^v ≠ 0)
      (Int.natAbs_ne_zero.mpr hu0), Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hnd]
  rw [he]
  refine ⟨hval, ?_, mul_ne_zero (by positivity) hu0⟩
  change oddPart (2^v*u) = u
  simp [oddPart,hval]

def factor (K : ℕ) (t s : ℤ) (z : R) : R :=
  if s=t then z else (oddPart (t-s) : R) + 2^(K-val2 (t-s))*z

def value (S : Finset ℤ) (K : ℕ) (t d : ℤ) (z invOdd : R) : R :=
  2^(if d=t then 0 else K-val2 (t-d)) * invOdd * ∏ s ∈ S.erase d, factor K t s z

/-- The full normalized product after replacing a crossing entry's missing
factor. Both actual entries have the same prefactor throughout the tile. -/
theorem crossing (S : Finset ℤ) (K i p w : ℕ) (t d j : ℤ) (z invOdd : R)
    (hp : (2:R)^p = 0) (hi : i<K) (hw : w ≤ K-i)
    (hd : t-d ≠ 0) (hv : val2 (t-d) ≤ i)
    (hm : d ∈ S) (hm' : d+2^(i+1)*j ∈ S) :
    let W := value S K t (d+2^(i+1)*j) z invOdd
    let c := value S K t d z invOdd
    let ratio := (2:R)^(i+1-val2 (t-d)) * Ring.inverse (factor K t d z)
    (∀ b : ℕ, (2:R)^(K-i+b) ∣ c*ratio^b) ∧
      W = ∑ b ∈ range (p-w), c*ratio^b*(j:R)^b := by
  dsimp only
  let v := val2 (t-d)
  let d' := d+2^(i+1)*j
  have hsub : t-d' = (t-d)-2^(i+1)*j := by dsimp [d']; ring
  obtain ⟨hval,hodd,hne⟩ := tile_shift (t-d) j i hd hv
  rw [← hsub] at hval hodd hne
  have hd0 : d ≠ t := by omega
  have hd1 : d' ≠ t := by omega
  let U := factor K t d z
  have hunit : IsUnit U := by
    obtain ⟨l,hl⟩ := odd_oddPart hd
    have hpos : K-v = (K-v-1)+1 := by dsimp [v]; omega
    have hn : IsNilpotent ((2:R)*((l:R)+2^(K-v-1)*z)) := ⟨p, by rw [mul_pow,hp,zero_mul]⟩
    convert hn.isUnit_one_add using 1
    change factor K t d z = _
    simp only [factor,if_neg hd0,hl,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    change _ + (2:R)^(K-v)*z = _
    conv_lhs => rw [hpos,pow_succ]
    ring
  let step := (2:R)^(i+1-v)
  let ρ := step * Ring.inverse U
  have hU : factor K t d' z = U-step*(j:R) := by
    simp [U,step,factor,hd0,hd1,hval,hodd,v]
    ring
  have heq : value S K t d' z invOdd * factor K t d' z = value S K t d z invOdd * U := by
    have hm1 : d' ∈ S := hm'
    simp only [value,if_neg hd0,if_neg hd1,hval,mul_assoc,U,prod_erase_mul _ _ hm1,prod_erase_mul _ _ hm]
  have hrel : value S K t d' z invOdd *(1-ρ*(j:R)) = value S K t d z invOdd := by
    apply hunit.mul_right_cancel
    rw [mul_assoc, show (1-ρ*(j:R))*U = factor K t d' z by
      rw [hU]; dsimp [ρ]; have hh := Ring.inverse_mul_cancel U hunit
      linear_combination (norm := ring_nf) -step*(j:R)*hh]
    exact heq
  have hfirst (d₁ : ℤ) (hd₁ : d₁ ≠ t) (h₁ : val2 (t-d₁) = v) :
      (2:R)^(K-i) ∣ value S K t d₁ z invOdd := by
    unfold value
    rw [if_neg hd₁,h₁]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow _ (by dsimp [v]; omega)
  have hρ : (2:R) ∣ ρ := dvd_mul_of_dvd_left (dvd_pow_self _ (by dsimp [v]; omega)) _
  refine ⟨fun b => ?_, ?_⟩
  · rw [pow_add]
    exact mul_dvd_mul (hfirst d hd0 rfl) (pow_dvd_pow_of_dvd hρ b)
  let N := p-w
  have hz : value S K t d' z invOdd * (ρ*(j:R))^N = 0 := by
    apply zero_dvd_iff.mp
    rw [← hp]
    apply (pow_dvd_pow (2:R) (show p ≤ (K-i)+N by dsimp [N]; omega)).trans
    rw [pow_add]
    exact mul_dvd_mul (hfirst d' hd1 hval) (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hρ _) N)
  change value S K t d' z invOdd = ∑ b ∈ range N, value S K t d z invOdd * ρ^b*(j:R)^b
  simp_rw [mul_assoc, ← mul_pow, ← hrel]
  rw [← mul_sum]
  linear_combination (norm := ring_nf) -value S K t d' z invOdd *
    (geom_sum_mul_neg (ρ*(j:R)) N) + hz

end ModeCount.Normalized
