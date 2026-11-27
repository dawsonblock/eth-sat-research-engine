import ModeCount.GridWeightSize
import ModeCount.SourceCostTraversal

namespace ModeCount.SourceCost
open Hermite Creation Finset

/-- Entries of the reciprocal loop, in signed grid order, with the target and
zero multiplicities removed. All nodes of this grid have integral coordinates. -/
noncomputable def otherWeights (a u h : ℕ) (t : ℤ) : List (ℤ × ℕ) :=
  (((nodes a).filter fun v => decide (v≠(t:ℚ) ∧ 0<taper u h v)).map
    fun v => (⌊v⌋, taper u h v))

private theorem signed_node (a : ℕ) {v : ℚ} (hv : v ∈ nodes a) :
    -((2:ℤ)^a) ≤ ⌊v⌋ ∧ ⌊v⌋ < (2:ℤ)^a ∧ (⌊v⌋ : ℚ)=v := by
  unfold nodes at hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [pow_succ] at hi'
  have iz : (i:ℤ)<2^a*2 := by exact_mod_cast hi'
  have val : point (2^a) i = (((i:ℤ)-(2:ℤ)^a : ℤ) : ℚ) := by simp [point]
  rw [val,Int.floor_intCast]
  exact ⟨by omega,by omega,rfl⟩

/-- Reduced rational widths for every order requested by the source node schedule. -/
theorem scheduled_weight_widths (a M u : ℕ) (hu : u≤M) (t : ℤ) (ht : (t:ℚ)∈nodes a)
    {j : ℕ} (hj : j<taper u (height M u) t) :
    let q := taper u (height M u) t
    let w := integerGridWeight (2^(a+1)) q t (otherWeights a u (height M u) t) j
    let denBits := (a+1)*(4*M+8*M*2^(a+1))
    let magBits := (a+2)*(20*M*2^(a+1)+4*M)
    w.den ≤ 2^denBits ∧ w.num.natAbs ≤ 2^(magBits+denBits) := by
  have mult (v : ℚ) : taper u (height M u) v ≤ 4*M := by
    have h := Nat.div_mul_le_self (3*M+u-1) u
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (show height M u*u ≤ 4*M by
      unfold height; omega)
  have target := signed_node a ht
  simp only [Int.floor_intCast] at target
  have diameter : (2:ℤ)^(a+1)=2^a*2 := pow_succ ..
  have absBound {x : ℤ} (lo : -(2:ℤ)^(a+1) ≤ x) (hi : x ≤ (2:ℤ)^(a+1)) :
      x.natAbs ≤ 2^(a+1) := by
    have z : (x.natAbs : ℤ) ≤ ((2^(a+1):ℕ):ℤ) := by
      rw [Int.natCast_natAbs]; exact_mod_cast (abs_le.mpr ⟨lo,hi⟩)
    exact_mod_cast z
  apply grid_weight_widths a _ M t _ (mult _) _ _ _ hj
  · simp only [otherWeights,List.length_map]
    apply List.length_filter_le .. |>.trans
    unfold nodes
    simp only [List.length_map]
    exact (List.length_filter_le ..).trans (List.length_range ..).le
  · exact absBound (by omega) (by omega)
  · intro sm hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨mem,filter⟩ := List.mem_filter.mp hv
    have test : v≠(t:ℚ) ∧ 0<taper u (height M u) v := of_decide_eq_true filter
    have s := signed_node a mem
    refine ⟨?_,absBound (by omega) (by omega),absBound (by omega) (by omega),test.2,mult _⟩
    intro he
    change ⌊v⌋=t at he
    exact test.1 (s.2.2.symm.trans (by rw [he]))

end ModeCount.SourceCost
