import ModeCount.MutableReciprocal
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Rat.Lemmas

namespace ModeCount.Hermite
open Finset

/-- The positive multiplicity case used in each pass over other active nodes. -/
theorem factorEntry_closed (r : ℚ) (m k : ℕ) :
    factorEntry r (m+1) k = (-r)^k * (Nat.choose (m+k) m : ℕ) := by
  rw [factorEntry_coeff]
  change PowerSeries.coeff k (PowerSeries.rescale (-r) (PowerSeries.invOneSubPow ℚ (m+1)).val) = _
  simp [PowerSeries.coeff_rescale,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

private theorem entry_den (r : ℚ) (m k n : ℕ) (hk : k ≤ n) :
    (factorEntry r (m+1) k).den ∣ r.den^n := by
  rw [factorEntry_closed]
  refine (Rat.mul_den_dvd _ _).trans ?_
  simpa [Rat.den_pow] using pow_dvd_pow r.den hk

/-- This common multiple is shared by every coefficient, even after
cancellation at odd primes. Its bit length adds across nodes. -/
def denominatorBudget (n : ℕ) (pairs : List (ℚ × ℕ)) : ℕ :=
  (pairs.map (fun rm => rm.1.den^n)).prod

private theorem sum_den {ι : Type*} (s : Finset ι) (f : ι → ℚ) (D : ℕ)
    (h : ∀ j∈s, (f j).den ∣ D) : (∑ j∈s, f j).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h a (by simp))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

/-- A bound valid even for an incomplete sum of the inner convolution loop. -/
theorem partial_den (n j : ℕ) (hj : j<n) (terms : Finset ℕ) (r : ℚ) (m D : ℕ)
    (state : ℕ → ℚ) (entries : ∀ i<n, (state i).den ∣ D)
    (indices : ∀ i∈terms, i≤j) :
    (∑ i∈terms, state i * factorEntry r (m+1) (j-i)).den ∣ D*r.den^n := by
  apply sum_den
  intro i hi
  have le := indices i hi
  exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (entries i (by omega))
    (entry_den r m _ _ (by omega)))

theorem array_den_bound (n D : ℕ) (pairs : List (ℚ × ℕ)) (state : ℕ → ℚ)
    (entries : ∀ i<n, (state i).den ∣ D) (positive : ∀ rm∈pairs, 0<rm.2) :
    ∀ j<n, (pairs.foldl (arrayStep n) state j).den ∣ D * denominatorBudget n pairs := by
  rw [array_fold_eq]
  induction pairs generalizing state D with
  | nil => simpa [denominatorBudget] using entries
  | cons rm rs ih =>
    obtain ⟨r,m⟩ := rm
    cases m with
    | zero => have := positive (r,0) (by simp); omega
    | succ m =>
      have step : ∀ i<n, (factorStep n state (r,m+1) i).den ∣ D*r.den^n := by
        intro i hi
        rw [factorStep,ite_eq_left hi]
        apply partial_den _ _ hi _ _ _ _ _ entries
        exact fun k hk => Nat.le_of_lt_succ (mem_range.mp hk)
      simpa [denominatorBudget,Nat.mul_assoc] using
        ih _ _ step (fun rm h => positive rm (List.mem_cons_of_mem _ h))

/-- An absolute bound on every intermediate convolution coefficient. The
exponent n is the Taylor length; taking logs makes this polynomial in the
Taylor lengths, multiplicities, ratio widths and number of visited nodes. -/
def magnitudeBudget (n : ℕ) (r : ℚ) (m : ℕ) : ℚ :=
  n * (2:ℚ)^(m+n) * (1+|r|)^n

theorem partial_magnitude (n j : ℕ) (hj : j<n) (terms : Finset ℕ) (r : ℚ) (m : ℕ)
    (state : ℕ → ℚ) (B : ℚ) (bound : ∀ i<n, |state i| ≤ B)
    (indices : terms ⊆ range (j+1)) :
    |∑ i∈terms, state i * factorEntry r (m+1) (j-i)| ≤ B * magnitudeBudget n r (m+1) := by
  have pos : 0 ≤ B := (abs_nonneg _).trans (bound 0 (by omega))
  have size : (terms.card:ℚ) ≤ n := by
    exact_mod_cast (card_le_card indices).trans ((card_range _).le.trans hj)
  let cap : ℚ := (2:ℚ)^(m+1+n)*(1+|r|)^n
  have hcap : 0≤cap := by dsimp [cap]; positivity
  calc _ ≤ ∑ i∈terms, |state i * factorEntry r (m+1) (j-i)| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i∈terms, B*cap := by
         apply sum_le_sum
         intro i hi
         have small := mem_range.mp (indices hi)
         rw [abs_mul,factorEntry_closed,abs_mul,abs_pow,abs_neg]
         rw [abs_of_nonneg (show 0 ≤ (((m+(j-i)).choose m : ℕ):ℚ) by positivity)]
         have hc : ((m+(j-i)).choose m : ℚ) ≤ (2:ℚ)^(m+1+n) := by
           exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
         have hp : |r|^(j-i) ≤ (1+|r|)^n :=
           (pow_le_pow_left₀ (abs_nonneg r) (by linarith : |r|≤1+|r|) _).trans
           (pow_le_pow_right₀ (by linarith [abs_nonneg r] : 1≤1+|r|) (by omega))
         apply mul_le_mul (bound i (by omega)) _ (by positivity) pos
         dsimp [cap]
         rw [mul_comm]
         exact mul_le_mul hc hp (by positivity) (by positivity)
       _ = (terms.card:ℚ)*(B*cap) := by simp
       _ ≤ (n:ℚ)*(B*cap) := mul_le_mul_of_nonneg_right size (mul_nonneg pos hcap)
       _ = _ := by dsimp [magnitudeBudget,cap]; ring

theorem array_magnitude_bound (n : ℕ) (pairs : List (ℚ × ℕ)) (state : ℕ → ℚ) (B : ℚ)
    (bound : ∀ i<n, |state i| ≤ B) (positive : ∀ rm∈pairs, 0<rm.2) :
    ∀ j<n, |pairs.foldl (arrayStep n) state j| ≤
      B * (pairs.map (fun rm => magnitudeBudget n rm.1 rm.2)).prod := by
  rw [array_fold_eq]
  induction pairs generalizing state B with
  | nil => simpa using bound
  | cons rm rs ih =>
    obtain ⟨r,m⟩ := rm
    cases m with
    | zero => have := positive (r,0) (by simp); omega
    | succ m =>
      have step : ∀ i<n, |factorStep n state (r,m+1) i| ≤ B*magnitudeBudget n r (m+1) := by
        intro i hi
        rw [factorStep,ite_eq_left hi]
        exact partial_magnitude n i hi _ r m state B bound (fun _ h => h)
      simpa [mul_assoc] using ih _ _ step (fun rm h => positive rm (List.mem_cons_of_mem _ h))

/-- Common denominators multiply over nodes, so bit lengths add. -/
theorem denominator_uniform (n D : ℕ) (pairs : List (ℚ × ℕ))
    (bound : ∀ x∈pairs, x.1.den ≤ D) :
    denominatorBudget n pairs ≤ D^(n*pairs.length) := by
  induction pairs with
  | nil => simp [denominatorBudget]
  | cons rm rs ih =>
    have hd := Nat.pow_le_pow_left (bound rm List.mem_cons_self) n
    have hr := ih (fun x h => bound x (List.mem_cons_of_mem _ h))
    simpa [denominatorBudget,Nat.mul_add,pow_add,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul hd hr

/-- A bound on the reduced numerator from the magnitude and odd/even
denominator estimates. This also applies to unfinished buffer updates. -/
theorem numerator_bound (x : ℚ) (D : ℕ) (hD : 0<D) (B : ℚ)
    (hd : x.den ∣ D) (hx : |x| ≤ B) : |(x.num : ℚ)| ≤ B * D := by
  have h : (x.num : ℚ) = x*x.den :=
    (div_eq_iff (by exact_mod_cast x.den_nz)).mp (Rat.num_div_den x)
  rw [h,abs_mul,abs_of_nonneg (show 0 ≤ (x.den : ℚ) by positivity)]
  exact mul_le_mul hx (by exact_mod_cast Nat.le_of_dvd hD hd) (by positivity)
    ((abs_nonneg x).trans hx)

end ModeCount.Hermite
