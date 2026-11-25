import ModeCount.Schedule

namespace ModeCount
open Finset

theorem packet_exponent_bound (lam d : ℕ) : 32768*aSched lam d ≤ lam := by
  have term (j) : uSched lam j = (lam/131072)/2^j := by
    simp only [uSched,Nat.div_div_eq_div_mul]
  have hs := sum_div_two_pow_le (lam/131072) (d+1)
  rw [sum_range_succ] at hs
  simp only [aSched,aPrev,term]
  omega

/-- Least integer whose tenth power covers the ninth power of the input size. -/
noncomputable def degreeLimit (s : ℕ) : ℕ :=
  Nat.find (show ∃ k : ℕ, s^9 ≤ k^10 from ⟨s+1,by
    exact (Nat.pow_le_pow_left (Nat.le_succ s) 9).trans
      (Nat.pow_le_pow_right (by omega) (by decide))⟩)

theorem degreeLimit_spec (s : ℕ) : s^9 ≤ (degreeLimit s)^10 := by
  unfold degreeLimit
  exact Nat.find_spec (p := fun k : ℕ => s^9≤k^10) _

/-- All active sizes satisfy the constructor's numeric admission checks for
large lambda. The size scale is the same ceiling-log interval as Schedule.lam.
The smaller-size direct route is handled separately. -/
theorem eventually_packing_schedule (C : ℕ) :
    ∃ cutoff, ∀ lam ≥ cutoff, ∀ d s M : ℕ,
    2^(lam-1) ≤ s → s≤2^lam → s≤M*Nat.sqrt lam → M≤C*s →
    let a := aSched lam d
    let L := 2^a
    let D := 2^(12*a)
    2*D^2*degreeLimit s ≤ M ∧ L*D≤M ∧ 2*L≤degreeLimit s ∧
    M*(2*L-1)+1≤2^(4*lam) ∧ uSched lam d ≤ M := by
  obtain ⟨N,hN⟩ := eventually_poly_le_two_pow 100 1
  refine ⟨max (100*(N+2)) (C+1),?_⟩
  intro lam h d s M hlo hhi hactive hM
  have hn : N≤lam/100 := by omega
  have hl : lam≤2^(lam/100) := by have := hN _ hn; simp only [pow_one] at this; omega
  have hC : C≤2^lam := by have := Nat.lt_two_pow_self (n:=lam); omega
  let a := aSched lam d
  let k := (9*lam+9)/10
  have ha : 32768*a≤lam := packet_exponent_bound _ _
  have large : 100≤lam := by omega
  have dm : 2^(lam-1-lam/100)≤M := by
    have he : lam-1-lam/100+lam/100=lam-1 := by omega
    apply Nat.le_of_mul_le_mul_right (c:=2^(lam/100)) _ (by positivity)
    rw [←pow_add,he]
    exact hlo.trans (hactive.trans (Nat.mul_le_mul_left _ ((Nat.sqrt_le_self _).trans hl)))
  have hdelta : degreeLimit s≤2^k := by
    apply Nat.find_min'
    calc s^9 ≤ (2^lam)^9 := Nat.pow_le_pow_left hhi _
         _ ≤ (2^k)^10 := by rw [←pow_mul,←pow_mul]; apply Nat.pow_le_pow_right (by decide); dsimp [k]; omega
  have powM {e : ℕ} (he : e≤lam-1-lam/100) : 2^e≤M :=
    (Nat.pow_le_pow_right (by decide) he).trans dm
  change 2*(2^(12*a))^2*degreeLimit s≤M ∧ 2^a*2^(12*a)≤M ∧ 2*2^a≤degreeLimit s ∧
    M*(2*2^a-1)+1≤2^(4*lam) ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc 2*(2^(12*a))^2*degreeLimit s ≤ 2*(2^(12*a))^2*2^k := Nat.mul_le_mul_left _ hdelta
         _ = 2^(1+12*a*2+k) := by rw [pow_add,pow_add,pow_one,← pow_mul]
         _ ≤ M := powM (by dsimp [k]; omega)
  · rw [←pow_add]; exact powM (by omega)
  · apply (Nat.pow_le_pow_iff_left (by decide : (10:ℕ)≠0)).mp
    calc (2*2^a)^10 = 2^((a+1)*10) := by rw [pow_mul,pow_succ' 2 a]
         _ ≤ 2^((lam-1)*9) := Nat.pow_le_pow_right (by decide) (by omega)
         _ ≤ s^9 := by rw [pow_mul]; exact Nat.pow_le_pow_left hlo _
         _ ≤ _ := degreeLimit_spec s
  · have hm2 : M≤2^(lam+lam) := by rw [pow_add]; exact hM.trans (Nat.mul_le_mul hC hhi)
    have hprod := Nat.mul_le_mul hm2 (show 2*2^a-1≤2^(a+1) by rw [pow_succ]; omega)
    rw [←pow_add] at hprod
    exact (Nat.succ_le_succ hprod).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  · exact (uSched_le lam d).trans (hl.trans (powM (by omega)))

end ModeCount
