import ModeCount.ReciprocalSize

namespace ModeCount.Hermite

/-- Bound the rational denominators for the reversed coefficient loop, even
if the Taylor data cancel. D is the common multiple from array_den_bound. -/
theorem horner_den_bound (x : ℚ) (n D : ℕ) (v : ℕ → ℚ)
    (hd : ∀ j<n, (v j).den ∣ D) :
    (NewtonArrays.horner x n v).den ∣ D*x.den^n := by
  induction n generalizing v with
  | zero => simp [NewtonArrays.horner]
  | succ n ih =>
    rw [NewtonArrays.horner]
    apply (Rat.add_den_dvd_lcm _ _).trans
    apply Nat.lcm_dvd
    · refine (Rat.mul_den_dvd _ _).trans ?_
      rw [pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_dvd_mul (ih _ (fun j h => hd _ (by omega))) (dvd_refl _)
    · exact (hd 0 (by omega)).trans (dvd_mul_right _ _)

theorem horner_magnitude_bound (x : ℚ) (n : ℕ) (v : ℕ → ℚ) (B : ℚ)
    (hB : 0≤B) (hv : ∀ j<n, |v j|≤B) :
    |NewtonArrays.horner x n v| ≤ B*(1+|x|)^n := by
  induction n generalizing v with
  | zero => simpa [NewtonArrays.horner] using hB
  | succ n ih =>
    rw [NewtonArrays.horner]
    have previous := ih (fun j => v (j+1)) (fun j hj => hv _ (by omega))
    have one : (1:ℚ) ≤ (1+|x|)^n := one_le_pow₀ (by linarith [abs_nonneg x])
    calc _ ≤ |NewtonArrays.horner x n (fun j => v (j+1))*x| + |v 0| := abs_add_le ..
         _ ≤ (B*(1+|x|)^n)*|x| + B := by
           rw [abs_mul]
           exact add_le_add (mul_le_mul_of_nonneg_right previous (abs_nonneg _)) (hv 0 (by omega))
         _ ≤ (B*(1+|x|)^n)*|x| + B*(1+|x|)^n :=
           add_le_add_right (by simpa using mul_le_mul_of_nonneg_left one hB) _
         _ = _ := by rw [pow_succ]; ring

/-- Both factors of the final weight and every Horner prefix have explicit
denominators. No reduction through two-adic valuation alone bounds odd parts. -/
theorem final_weight_den (atZero x : ℚ) (j n D : ℕ) (v : ℕ → ℚ)
    (hd : ∀ i<n, (v i).den ∣ D) :
    (PythonRecoveryWord.weight atZero x j (NewtonArrays.horner x n v)).den ∣
      (atZero.den*x.den^j)*(D*x.den^n) := by
  unfold PythonRecoveryWord.weight
  apply (Rat.mul_den_dvd _ _).trans
  apply Nat.mul_dvd_mul _ (horner_den_bound x n D v hd)
  simpa [Rat.den_pow] using Rat.mul_den_dvd atZero (x^j)

end ModeCount.Hermite
