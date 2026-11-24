import Std

namespace ModeCount.Hermite

/-- Horner form of the finite sum Σ j min(j,k) 2^(n-j), for 1 ≤ j ≤ n. -/
def weighted (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * weighted k n + (n+1) * min (n+1) k

private theorem saturated (k n : Nat) (hn : n ≤ k) :
    weighted k n + n*(n+2) + (2*n+6) = 6*2^n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have prev := ih (by omega)
    rw [weighted, Nat.min_eq_left hn, Nat.pow_succ]
    grind

/-- k+d=n avoids truncated subtraction. The statement is valid also for k=0. -/
theorem closedForm (k d : Nat) :
    weighted k (k+d) + (2*k+6)*2^d + k*(k+d+2) = 6*2^(k+d) := by
  induction d with
  | zero =>
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using saturated k k (Nat.le_refl _)
  | succ d ih =>
    rw [Nat.add_succ, weighted, Nat.min_eq_right (by omega), Nat.pow_succ, Nat.pow_succ]
    grind

/-- Budget bound including the last coefficient of the complete local jet. -/
theorem guard_le (h M k d a : Nat) (hh : h*k ≤ 4*M) (ha : k+d ≤ a) :
    h * weighted k (k+d) + (h*k-1)*(k+d+1) ≤
      6*h*2^(k+d) + 4*M*(a+1) := by
  have hw : weighted k (k+d) ≤ 6*2^(k+d) := by have := closedForm k d; omega
  have h1 := Nat.mul_le_mul_left h hw
  have h2 := Nat.mul_le_mul (show h*k-1 ≤ 4*M by omega) (show k+d+1 ≤ a+1 by omega)
  grind

#print axioms guard_le
#print axioms closedForm
end ModeCount.Hermite
