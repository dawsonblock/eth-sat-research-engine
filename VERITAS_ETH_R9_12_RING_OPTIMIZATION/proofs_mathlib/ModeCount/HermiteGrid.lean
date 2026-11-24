import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import ModeCount.HermiteLoss

namespace ModeCount.Hermite
open Finset

/-- One residue class among B full blocks of size m has exactly B members. -/
theorem residue_count (m B r : ℕ) (hr : r < m) :
    ((range (m*B)).filter (fun x => x % m = r)).card = B := by
  have hm : 0 < m := by omega
  refine Eq.trans ?_ (card_range B)
  apply card_bij' (fun x _ => x / m) (fun y _ => y*m+r)
  · intro x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
      (by simpa [Nat.mul_comm] using mem_range.mp (mem_filter.mp hx).1))
  · intro y hy
    have hnext : (y+1)*m ≤ B*m := Nat.mul_le_mul_right m (mem_range.mp hy)
    apply mem_filter.mpr
    constructor
    · apply mem_range.mpr
      rw [Nat.mul_comm m B]
      rw [Nat.add_mul, Nat.one_mul] at hnext
      omega
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  · intro x hx
    have he := (mem_filter.mp hx).2
    have hh := Nat.div_add_mod x m
    rw [Nat.mul_comm m] at hh
    omega
  · intro y _
    rw [Nat.mul_comm y m, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- v₂(x-t)=v is the residue class x=t+2^v mod 2^(v+1).  The modulus
is a divisor of the full grid length regardless of the centre t. -/
theorem shell_count (v d t : ℕ) :
    ((range (2^(v+1+d))).filter (fun x =>
      x % 2^(v+1) = (t+2^v) % 2^(v+1))).card = 2^d := by
  rw [pow_add 2 (v+1) d]
  exact residue_count _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- Identify the Horner computation with the manuscript's explicit finite sum. -/
theorem weighted_sum (k n : ℕ) :
    weighted k n = ∑ r ∈ range n, (r+1)*min (r+1) k * 2^(n-1-r) := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    rw [weighted, ih, sum_range_succ, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro r hr
      have h : n+1-1-r = (n-1-r)+1 := by have := mem_range.mp hr; omega
      rw [h, pow_succ]
      ring
    · simp

/-- The actual schedule covers the full-jet loss, with the manuscript's
ceiling for h and the requested M,a,u,i inequalities as inputs. -/
theorem manuscript_precision (M a u i p : ℕ) (hi : i < u) (hu : u ≤ a) (hM : u ≤ M) :
    let h := (3*M+u-1)/u
    p+h*weighted (u-i) (a-i)+(h*(u-i)-1)*(a-i+1) ≤
      p+8*h*2^(a-i)+8*M*(a+1) := by
  dsimp only
  let h := (3*M+u-1)/u
  have hhu : h*u ≤ 4*M := (Nat.div_mul_le_self _ _).trans (by omega)
  have hhk : h*(u-i) ≤ 4*M := (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hhu
  have he : u-i+(a-u) = a-i := by omega
  have hh := guard_le h M (u-i) (a-u) a hhk (by omega)
  rw [he] at hh
  change p + h * _ + (h*(u-i)-1)*(a-i+1) ≤ p + 8*h*2^(a-i) + 8*M*(a+1)
  have h8 : 6*h*2^(a-i) ≤ 8*h*2^(a-i) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h4 : 4*M*(a+1) ≤ 8*M*(a+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  omega

#print axioms manuscript_precision
#print axioms shell_count
#print axioms weighted_sum
end ModeCount.Hermite
