import ModeCount.NativeProduct
import Mathlib.Data.Nat.Log

namespace ModeCount.NativeProduct
/-- Uniform bounds for every scratch slot, including discarded high slots. -/
def bounded (v : ℕ → ℤ) (B : ℤ) := ∀ j, |v j| ≤ B

private theorem bounded_addAt (v : ℕ → ℤ) {A B : ℤ} (hv : bounded v A)
    (i : ℕ) {d : ℤ} (hd : |d| ≤ B) : bounded (addAt v i d) (A+B) := by
  intro j
  by_cases hj : j = i
  · simpa [addAt, hj] using (abs_add_le (v i) d).trans (add_le_add (hv i) hd)
  · have := hv j
    have := (abs_nonneg d).trans hd
    simp [addAt, hj]; omega

private theorem bounded_loop (step : ℕ → (ℕ → ℤ) → (ℕ → ℤ)) (v : ℕ → ℤ)
    (m : ℕ) (A D : ℤ) (hv : bounded v A)
    (hs : ∀ i < m, ∀ w C, bounded w C → bounded (step i w) (C+D)) :
    bounded (loop step v m) (A+m*D) := by
  induction m with
  | zero => simpa [loop] using hv
  | succ m ih =>
    rw [loop]
    convert hs m (by omega) _ _ (ih (fun i hi => hs i (by omega))) using 1 <;> push_cast <;> ring

private theorem bounded_convolve (e : ℕ) (l r : ℕ → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hl : ∀ j < e, |l j| ≤ B) (hr : ∀ j < e, |r j| ≤ B) :
    bounded (convolve e l r) ((e:ℤ)*(e*(B*B))) := by
  unfold convolve
  rw [← zero_add ((e:ℤ)*_)]
  apply bounded_loop
  · intro j; simp
  intro i hi v C hv
  split_ifs
  · intro j
    exact (hv j).trans (le_add_of_nonneg_right (by positivity))
  · apply bounded_loop _ _ _ _ _ hv
    intro j hj w D hw
    apply bounded_addAt _ hw
    rw [abs_mul]
    exact mul_le_mul (hl i hi) (hr j hj) (abs_nonneg _) hB

private theorem bounded_trim (p e count : ℕ) (tap : ℕ → ℕ) (n : ℕ)
    (v : ℕ → ℤ) (C : ℤ) (hv : bounded v C) :
    bounded (trim (wideMask p) count tap e n v) (C+n*(count*((2:ℤ)^p))) := by
  induction n generalizing v C with
  | zero => simpa [trim] using hv
  | succ n ih =>
    rw [trim]
    have top : |wideMask p (v (e+n))| ≤ (2:ℤ)^p := by
      unfold wideMask
      push_cast
      rw [abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
      exact (Int.emod_lt_of_pos _ (by positivity)).le
    have level : bounded (reduceAt (wideMask p) count tap n e v) (C+count*(2:ℤ)^p) := by
      simp only [reduceAt]
      split_ifs
      · intro j
        exact (hv j).trans (le_add_of_nonneg_right (by positivity))
      · apply bounded_loop _ _ _ _ _ hv
        intro i _ w D hw
        apply bounded_addAt _ hw
        simpa using top
    convert ih _ _ level using 1 <;> push_cast <;> ring

/-- For canonical inputs every intermediate wide scratch slot has a polynomial
bit length. Taking n remaining reductions from a partially convolved matrix
also bounds prefixes of either loop by the same monotonic estimates. -/
theorem scratch_bound (p e count : ℕ) (tap : ℕ → ℕ) (l r : ℕ → ℤ)
    (hl : ∀ j < e, |l j| ≤ (2:ℤ)^p) (hr : ∀ j < e, |r j| ≤ (2:ℤ)^p)
    (n : ℕ) :
    bounded (trim (wideMask p) count tap e n (convolve e l r))
      ((e:ℤ)*(e*((2:ℤ)^p*(2:ℤ)^p)) + n*(count*(2:ℤ)^p)) :=
  bounded_trim _ _ _ _ _ _ _ (bounded_convolve _ _ _ _ (by positivity) hl hr)


/-- A magnitude bound after masking arbitrary signed inputs. A separate sign
bit suffices in the integer model. Boost allocation capacity is implementation-specific. -/
theorem scratch_bits (p e n count : ℕ) (hn : n ≤ e) (hc : count ≤ e) (tap : ℕ → ℕ)
    (l r : ℕ → ℤ) (j : ℕ) :
    |trim (wideMask p) count tap e n (convolve e (wideMask p ∘ l) (wideMask p ∘ r)) j|
      < (2:ℤ)^(2*(p+Nat.clog 2 e)+2) := by
  let B : ℤ := 2^p
  let D : ℤ := 2^(Nat.clog 2 e)
  have mask (z : ℤ) : |wideMask p z| ≤ B := by
    unfold wideMask B
    push_cast
    rw [abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact (Int.emod_lt_of_pos _ (by positivity)).le
  have he : (e:ℤ)≤D := by
    dsimp [D]; exact_mod_cast Nat.le_pow_clog (by decide : 1<2) e
  have bb : B≤B*B := by
    have hb : 1≤B := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hb (show 0≤B by dsimp [B]; positivity)
  have h1 : (e:ℤ)*(e*(B*B))≤D*(D*(B*B)) := by dsimp [B,D] at *; gcongr
  have h2 : (n:ℤ)*(count*B)≤D*(D*(B*B)) := by
    have hN : (n:ℤ)≤D := (by exact_mod_cast hn : (n:ℤ)≤e).trans he
    have hC : (count:ℤ)≤D := (by exact_mod_cast hc : (count:ℤ)≤e).trans he
    dsimp [B,D] at *; gcongr
  apply (scratch_bound p e count tap _ _ (fun i _ => mask (l i)) (fun i _ => mask (r i)) n j).trans_lt
  apply (add_le_add h1 h2).trans_lt
  have positive : 0<D*(D*(B*B)) := by dsimp [D,B]; positivity
  rw [show 2*(p+Nat.clog 2 e)+2 = (Nat.clog 2 e + Nat.clog 2 e + p + p)+2 by omega]
  simp only [pow_add]
  dsimp [B,D] at *
  nlinarith only [positive]

/-- PyTuple sizes fit in a signed size word. Products and all live indices
therefore fit the corresponding unsigned size word on the native loop path. -/
theorem index_bounds {e bits i j k tap : ℕ} (positive : 0<e) (size : e<2^bits)
    (hi : i<e) (hj : j<e) (lo : e≤k) (live : k<NativeIndex.productSize e)
    (ht : tap<e) :
    2*e < 2^(bits+1) ∧ NativeIndex.productIndex i j < NativeIndex.productSize e ∧
      NativeIndex.tapIndex k e tap < k ∧ NativeIndex.tapIndex k e tap < NativeIndex.productSize e := by
  simp only [NativeIndex.productSize, NativeIndex.productIndex, NativeIndex.tapIndex, pow_succ] at *
  omega

section Counts
variable {S : Type*} [CommRing S] [DecidableEq S]

def multiplyAdds (e : ℕ) (l : ℕ → S) : ℕ :=
  ∑ i ∈ Finset.range e, if l i = 0 then 0 else e

/-- A zero masked top skips all taps. Count the subtraction visits using
the same successive states and traversal as trim. -/
def tapVisits (mask : S → S) (count : ℕ) (tap : ℕ → ℕ) (e : ℕ) :
    ℕ → (ℕ → S) → ℕ
  | 0,_ => 0
  | n+1,v => (if mask (v (e+n)) = 0 then 0 else count) +
      tapVisits mask count tap e n (reduceAt mask count tap n e v)

theorem loop_counts (e count : ℕ) (mask : S → S)
    (tap : ℕ → ℕ) (l r : ℕ → S) :
    multiplyAdds e (mask ∘ l) + tapVisits mask count tap e (e-1)
      (convolve e (mask ∘ l) (mask ∘ r)) ≤ e*e+(e-1)*count := by
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _ ∈ Finset.range e, e := by
        apply Finset.sum_le_sum
        intro i _; split_ifs <;> omega
      _ = _ := by simp
  · have visits (n : ℕ) (v : ℕ → S) : tapVisits mask count tap e n v ≤ n*count := by
      induction n generalizing v with
      | zero => simp [tapVisits]
      | succ n ih =>
        rw [tapVisits, Nat.succ_mul, add_comm (n*count)]
        apply Nat.add_le_add _ (ih _)
        split_ifs <;> omega
    apply visits

end Counts
end ModeCount.NativeProduct
