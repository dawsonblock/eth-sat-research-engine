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

/-- A common denominator for all rolling weights. This is independent of
the number of transitions already performed. -/
theorem rolling_denominator (outer x : ℚ) (q D : ℕ) (v : ℕ → ℚ)
    (hd : ∀ i<q, (v i).den ∣ D) (j : ℕ) (hj : j<q) :
    (rollingWeight outer x q v j).den ∣ outer.den*D*x.den^q := by
  rw [rollingWeight_eq _ _ _ _ _ hj]
  have h := final_weight_den outer x j (q-j) D v (fun i hi => hd i (by omega))
  have e : j+(q-j)=q := by omega
  rwa [show outer.den*x.den^j*(D*x.den^(q-j)) =
    outer.den*D*(x.den^j*x.den^(q-j)) by ring, ←pow_add,e] at h

theorem rolling_magnitude (outer x : ℚ) (q : ℕ) (v : ℕ → ℚ) (B : ℚ)
    (hB : 0≤B) (hv : ∀ i<q, |v i|≤B) (j : ℕ) (hj : j<q) :
    |rollingWeight outer x q v j| ≤ |outer| *B*(1+|x|)^q := by
  rw [rollingWeight_eq _ _ _ _ _ hj, PythonRecoveryWord.weight, abs_mul, abs_mul, abs_pow]
  have hor := horner_magnitude_bound x (q-j) v B hB (fun i hi => hv i (by omega))
  have pw := pow_le_pow_left₀ (abs_nonneg x) (by linarith : |x| ≤ 1+|x|) j
  calc
    _ ≤ (|outer| *(1+|x|)^j) * (B*(1+|x|)^(q-j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left pw (abs_nonneg _)) hor (abs_nonneg _) (by positivity)
    _ = |outer| *B*((1+|x|)^j*(1+|x|)^(q-j)) := by ring
    _ = _ := by rw [←pow_add,show j+(q-j)=q by omega]

/-- Reduced denominators of both native Fraction multiplication results that
feed the subtraction. Unreduced integer products inside Fraction have a
separate implementation cost. -/
theorem advance_denominators (outer x : ℚ) (q D : ℕ) (v : ℕ → ℚ)
    (hd : ∀ i<q, (v i).den ∣ D) (j : ℕ) (hj : j+1<q) :
    let common := outer.den*D*x.den^(q+1)
    (rollingWeight outer x q v j * x).den ∣ common ∧
      (PythonRecoveryWord.tailScale outer x q * v (q-(j+1))).den ∣ common := by
  dsimp only
  constructor
  · refine (Rat.mul_den_dvd _ _).trans ?_
    rw [pow_succ, ←Nat.mul_assoc]
    exact Nat.mul_dvd_mul (rolling_denominator _ _ _ _ _ hd _ (by omega)) (dvd_refl _)
  · unfold PythonRecoveryWord.tailScale
    refine (Rat.mul_den_dvd _ _).trans ((Nat.mul_dvd_mul
      ((Rat.mul_den_dvd _ _).trans (by rw [Rat.den_pow])) (hd _ (by omega))).trans ?_)
    rw [pow_succ]
    exact dvd_of_eq (by ring : outer.den*x.den^q*D=outer.den*D*x.den^q) |>.trans
      (by rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

/-- Substitute the actual reciprocal array seeded by [1,0,...]. The
common denominator and numerator bound are derived from the node data. -/
theorem rolling_array_storage (outer x : ℚ) (q : ℕ) (pairs : List (ℚ × ℕ))
    (positive : ∀ rm∈pairs, 0<rm.2) (j : ℕ) (hj : j<q) :
    let v := pairs.foldl (arrayStep q) (fun i => if i=0 then 1 else 0)
    let w := rollingWeight outer x q v j
    let D := outer.den * denominatorBudget q pairs * x.den^q
    let B := (pairs.map (fun rm => magnitudeBudget q rm.1 rm.2)).prod
    w.den ∣ D ∧ |(w.num : ℚ)| ≤ (|outer| * B * (1+|x|)^q) * D := by
  dsimp only
  let seed := fun i : ℕ => if i=0 then (1:ℚ) else 0
  have den := array_den_bound q 1 pairs seed (by intro i _; by_cases h : i=0 <;> simp [seed,h])
    positive
  simp only [one_mul] at den
  have mag := array_magnitude_bound q pairs seed 1 (by intro i _; by_cases h : i=0 <;> simp [seed,h])
    positive
  simp only [one_mul] at mag
  have d := rolling_denominator outer x q _ _ den j hj
  have denPos (ps : List (ℚ × ℕ)) : 0<denominatorBudget q ps := by
    induction ps with
    | nil => simp [denominatorBudget]
    | cons rm rest ih =>
      exact Nat.mul_pos (pow_pos rm.1.den_pos _) ih
  have b0 := (abs_nonneg _).trans (mag 0 (by omega))
  exact ⟨d,numerator_bound _ _ (Nat.mul_pos (Nat.mul_pos outer.den_pos (denPos pairs)) (pow_pos x.den_pos _))
    _ d (rolling_magnitude _ _ _ _ _ b0 mag j hj)⟩

end ModeCount.Hermite
