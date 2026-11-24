import ModeCount.HermiteGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace ModeCount.Hermite
open Finset

/-- Sum a function of the exact upper shell over the grid. -/
private theorem upper_sum {I : Type*} (s : Finset I) (v : I → ℕ) (i n : ℕ)
    (f : ℕ → ℤ) (hb : ∀ x ∈ s, v x ≤ i+n) :
    (∑ x ∈ s, if i < v x then f (v x-i) else 0) =
    ∑ r ∈ range n, ((s.filter (fun x => v x = i+(r+1))).card : ℤ) * f (r+1) := by
  classical
  have step (x : I) (hx : x ∈ s) :
      (if i < v x then f (v x-i) else 0) =
      ∑ r ∈ range n, if v x = i+(r+1) then f (r+1) else 0 := by
    by_cases h : i < v x
    · have hmem : v x-i-1 ∈ range n := mem_range.mpr (by have := hb x hx; omega)
      rw [if_pos h, sum_eq_single_of_mem _ hmem]
      · rw [if_pos (by omega), show v x-i-1+1 = v x-i by omega]
      · intro j _ hj
        exact if_neg (by omega)
    · simp [h, show ∀ r, v x ≠ i+(r+1) by intro r; omega]
  rw [sum_congr rfl step, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp

/-- Combine the two translated valuation histograms. The three alternatives
express the ultrametric relation for v₂(x), v₂(t−x), and v₂(t)=i. -/
theorem loss_from_shells {I : Type*} (s : Finset I) (l r : I → ℕ) (i k n h : ℕ)
    (hcase : ∀ x ∈ s, (l x = r x ∧ l x ≤ i) ∨ (l x=i ∧ i<r x) ∨ (r x=i ∧ i<l x))
    (hl : ∀ x ∈ s, l x ≤ i+n) (hr : ∀ x ∈ s, r x ≤ i+n)
    (hcount : ∀ j ∈ range n,
      (s.filter (fun x => l x = i+(j+1))).card = 2^(n-1-j) ∧
      (s.filter (fun x => r x = i+(j+1))).card = 2^(n-1-j)) :
    (∑ x ∈ s, ((h*(i+k-l x) : ℕ):ℤ)*((l x:ℤ)-(r x:ℤ))) =
      -((h*weighted k n : ℕ):ℤ) := by
  classical
  let f := fun j : ℕ => ((h*(k-j)*j : ℕ):ℤ)
  let g := fun j : ℕ => ((h*k*j : ℕ):ℤ)
  have point (x : I) (hx : x ∈ s) :
      ((h*(i+k-l x) : ℕ):ℤ)*((l x:ℤ)-(r x:ℤ)) =
      (if i<l x then f (l x-i) else 0) - (if i<r x then g (r x-i) else 0) := by
    rcases hcase x hx with ⟨e,le⟩ | ⟨e,lt⟩ | ⟨e,lt⟩
    · simp [← e, Nat.not_lt.mpr le]
    · simp [e, lt, g, Nat.cast_sub (Nat.le_of_lt lt)]; ring
    · have en : i+k-l x = k-(l x-i) := by omega
      simp [e, lt, en, f, Nat.cast_sub (Nat.le_of_lt lt)]
  rw [sum_congr rfl point, sum_sub_distrib, upper_sum _ _ _ _ _ hl,
    upper_sum _ _ _ _ _ hr, ← sum_sub_distrib, weighted_sum, Nat.cast_mul,
    Nat.cast_sum, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  rw [(hcount j hj).1, (hcount j hj).2]
  have hk : ((k-(j+1):ℕ):ℤ) = (k:ℤ)-(min (j+1) k:ℕ) := by omega
  simp only [f, g, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hk]
  ring

#print axioms loss_from_shells
end ModeCount.Hermite
