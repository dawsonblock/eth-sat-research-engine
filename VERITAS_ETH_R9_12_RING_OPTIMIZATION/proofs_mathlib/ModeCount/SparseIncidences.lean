import Mathlib.Tactic
import Mathlib.Data.Finset.Interval

namespace ModeCount.SparseIncidences
open Finset
variable {V I R : Type*} [DecidableEq V] [CommRing R]

/-- The signed subset sum used by sparse.incidence_coefficient. -/
def coefficient (f : Finset V → R) (s : Finset V) : R :=
  ∑ t ∈ s.powerset, (-1 : R)^(s.card-t.card) * f t

private theorem split (f : Finset V → R) (s : Finset V) (a : V) (fresh : a∉s) :
    coefficient f (insert a s) = coefficient (fun t => f (insert a t)) s - coefficient f s := by
  rw [coefficient,card_insert_of_notMem fresh,sum_powerset_insert fresh]
  unfold coefficient
  rw [sub_eq_add_neg,←sum_neg_distrib,add_comm]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl; intro t ht
    rw [card_insert_of_notMem (fun h => fresh (mem_powerset.mp ht h)),Nat.add_sub_add_right]
  · apply sum_congr rfl; intro t ht
    have sz := card_le_card (mem_powerset.mp ht)
    rw [show s.card+1-t.card=(s.card-t.card)+1 by omega,pow_succ]
    ring

/-- Zeta summation of the signed coefficients recovers the input table at
each Boolean assignment, also when the coefficient ring has zero divisors. -/
theorem recover (s : Finset V) (f : Finset V → R) :
    ∑ t ∈ s.powerset, coefficient f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [coefficient]
  | @insert a s fresh ih =>
    rw [sum_powerset_insert fresh]
    have changeSum : (∑ t ∈ s.powerset, coefficient f (insert a t)) =
        ∑ t ∈ s.powerset, (coefficient (fun b => f (insert a b)) t - coefficient f t) := by
      apply sum_congr rfl; intro t ht
      exact split f t a (fun h => fresh (mem_powerset.mp ht h))
    rw [changeSum,sum_sub_distrib,ih,ih]
    ring

variable [Fintype V] [Fintype I] [DecidableEq I]

private theorem row (f : Finset V → R) (scope x : Finset V) :
    f (scope ∩ x) = ∑ t : Finset V,
      if t ⊆ scope ∧ t ⊆ x then coefficient f t else 0 := by
  classical
  rw [←recover (scope ∩ x) f,←sum_filter]
  congr 1
  ext t
  simp [subset_inter_iff]

/-- Choosing one incidence subset per equation yields a coefficient
product. The number of Boolean assignments extending the chosen union is
exactly the free-variable multiplicity in the variable vertices. -/
theorem common_sum (scope : I → Finset V) (f : I → Finset V → R) :
    (∑ x : Finset V, ∏ i, f i (scope i ∩ x)) =
      ∑ choices : I → Finset V, if ∀ i, choices i ⊆ scope i then
        (2 : R)^(Fintype.card V - (univ.biUnion choices).card) *
          ∏ i, coefficient (f i) (choices i) else 0 := by
  classical
  simp_rw [row (R:=R),Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro choices _
  let U := univ.biUnion choices
  let weight := ∏ i, coefficient (f i) (choices i)
  have localProduct (x : Finset V) :
      (∏ i, if choices i ⊆ scope i ∧ choices i ⊆ x then coefficient (f i) (choices i) else 0) =
      if (∀ i, choices i ⊆ scope i) ∧ U ⊆ x then weight else 0 := by
    by_cases h : (∀ i, choices i ⊆ scope i) ∧ U ⊆ x
    · have ok (i : I) : choices i ⊆ scope i ∧ choices i ⊆ x :=
        ⟨h.1 i,(subset_biUnion_of_mem choices (mem_univ i)).trans h.2⟩
      simp [ok,h,weight]
    · have miss : ∃ i, ¬(choices i ⊆ scope i ∧ choices i ⊆ x) := by
        by_contra! ok
        exact h ⟨fun i => (ok i).1,biUnion_subset.mpr (fun i _ => (ok i).2)⟩
      obtain ⟨i,hi⟩ := miss
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [localProduct]
  by_cases valid : ∀ i, choices i ⊆ scope i
  · simp only [valid,implies_true,true_and,ite_true,←sum_filter,sum_const,nsmul_eq_mul]
    have interval : univ.filter (fun x : Finset V => U ⊆ x) = Icc U univ := by ext; simp
    rw [interval,card_Icc_finset (subset_univ _),card_univ,Nat.cast_pow,Nat.cast_ofNat]
  · simp [valid]

end ModeCount.SparseIncidences
