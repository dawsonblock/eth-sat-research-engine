import ModeCount.SparseSourceGroups

namespace ModeCount.SparseHeavyBranches
open Finset SparseQueryValue
open scoped Classical
noncomputable section

variable {I H F : Type} [Fintype I] [LinearOrder I] [Fintype H] [LinearOrder H]
  [Fintype F] [LinearOrder F]

/-- Terms that survive a heavy assignment collapse to their free parts.
Only an odd fiber remains after the source XOR updates. -/
def restrictRow (ms : Finset (Finset (H⊕F))) (h : Finset H) : Finset (Finset F) :=
  univ.filter fun w => (((ms.filter fun m => m.toLeft⊆h ∧ m.toRight=w).card : ℕ) : ZMod 2)=1

private theorem restrict_hits (ms : Finset (Finset (H⊕F))) (h : Finset H) (f : Finset F) :
    (hits ms (h.disjSum f) : ZMod 2) = (hits (restrictRow ms h) f : ZMod 2) := by
  classical
  let live := ms.filter (fun m => m.toLeft ⊆ h)
  have start : ms.filter (· ⊆ h.disjSum f)=live.filter (fun m => m.toRight⊆f) := by
    ext; simp [live,subset_disjSum,and_assoc]
  have one (w : Finset F) : live.filter (fun m => m.toRight=w) =
      ms.filter (fun m => m.toLeft⊆h ∧ m.toRight=w) := by ext; simp [live,and_assoc]
  have partition := Finset.sum_card_fiberwise_eq_card_filter live f.powerset Finset.toRight
  unfold hits
  simp only [Int.cast_natCast,start]
  have cast := congrArg (fun t : ℕ => (t : ZMod 2)) partition
  simp only [mem_powerset,Nat.cast_sum,one] at cast
  rw [←cast]
  have rhs : ((restrictRow ms h).filter (·⊆f)).card =
      (f.powerset.filter fun w => (((ms.filter fun m => m.toLeft⊆h ∧ m.toRight=w).card : ℕ) : ZMod 2)=1).card := by
    congr 1; ext; simp [restrictRow,and_comm]
  rw [rhs,←sum_boole]
  apply sum_congr rfl; intro w _
  generalize (↑(ms.filter (fun m => m.toLeft⊆h ∧ m.toRight=w)).card : ZMod 2)=z
  have alternatives : z=0 ∨ z=1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases alternatives with rfl|rfl <;> simp

private theorem branch_passes (ms : I → Finset (Finset (H⊕F))) (h : Finset H) (f : Finset F) :
    h.disjSum f ∈ models ms ↔ f ∈ models (fun i => restrictRow (ms i) h) := by
  have zero (v : ℤ) : Even v ↔ (v : ZMod 2)=0 := by
    rw [even_iff_two_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  simp only [models,mem_filter,mem_univ,true_and,zero,restrict_hits]

abbrev live (ms : I → Finset (Finset F)) := {i : I // ms i ≠ ∅}

private theorem drop_empty (ms : I → Finset (Finset F)) :
    models (fun i : live ms => ms i.val)=models ms := by
  ext f
  simp only [models,mem_filter,mem_univ,true_and]
  constructor
  · intro all i
    by_cases hi : ms i=∅
    · simp [hi,hits]
    · exact all ⟨i,hi⟩
  · intro all i; exact all i.val

private theorem inconsistent (ms : I → Finset (Finset F)) (dead : ∃ i,ms i={∅}) :
    models ms=∅ := by
  obtain ⟨i,eq⟩ := dead
  apply eq_empty_iff_forall_notMem.mpr; intro f mem
  have bad := (mem_filter.mp mem).2 i
  have val : hits (ms i) f=1 := by rw [eq,hits,filter_true_of_mem (by simp),card_singleton]; rfl
  rw [val] at bad
  norm_num at bad

/-- Source branch alternatives: a unit violation, no remaining equations,
a direct fallback, or the recursively contracted sparse system. -/
def branch (n s : ℕ) (hs : 2 ≤ s) (strong : Bool)
    (ms : I → Finset (Finset F)) (fallback : Bool) : ℕ := by
  classical
  exact if ∃ i, ms i={∅} then 0 else if ∀ i,ms i=∅ then 2^Fintype.card F else
    if fallback then (∑ x : Finset F, if ∀ i,Even (hits (ms i) x) then 1 else 0) else
      SparseSourceGroups.run (fun i : live ms => ms i.val) n s hs strong

theorem branch_count (n s : ℕ) (hs : 2 ≤ s) (enough : Fintype.card F ≤ n) (strong : Bool)
    (ms : I → Finset (Finset F)) (fallback : Bool) :
    branch n s hs strong ms fallback=(models ms).card := by
  classical
  unfold branch
  split
  · rename_i dead; simp [inconsistent ms dead]
  split
  · rename_i empty
    simp [models,empty,hits,Fintype.card_finset]
  split
  · simp [models]
  · rw [SparseSourceGroups.exact_count _ _ _ _ enough,drop_empty]

/-- Each original assignment has exactly one heavy part and one free part.
The stored precision remains n+1 across substitution and modular accumulation. -/
theorem exact_count (ms : I → Finset (Finset (H⊕F)))
    (s : ℕ) (hs : 2 ≤ s) (strong : Bool) (fallback : Finset H → Bool) :
    let n := Fintype.card H+Fintype.card F
    (∑ h : Finset H,branch n s hs strong (fun i => restrictRow (ms i) h) (fallback h)) %
      (2^(n+1))=(models ms).card := by
  classical
  dsimp only
  simp_rw [branch_count _ _ hs (Nat.le_add_left ..)]
  let eq : (Finset H × Finset F) ≃ Finset (H⊕F) :=
    ⟨fun p => p.1.disjSum p.2,fun t => (t.toLeft,t.toRight),by intro p; simp,fun _ => toLeft_disjSum_toRight⟩
  have cnt : (∑ h : Finset H,(models (fun i => restrictRow (ms i) h)).card)=(models ms).card := by
    have all := eq.sum_comp (fun x => if x∈models ms then 1 else (0:ℕ))
    rw [Fintype.sum_prod_type] at all
    simpa [eq,branch_passes] using all
  rw [cnt,Nat.mod_eq_of_lt]
  have le := card_le_univ (models ms)
  simp only [Fintype.card_finset,Fintype.card_sum] at le
  exact le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end
end ModeCount.SparseHeavyBranches
