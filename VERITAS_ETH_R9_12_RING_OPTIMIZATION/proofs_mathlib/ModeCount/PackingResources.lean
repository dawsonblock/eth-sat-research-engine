import ModeCount.PackingRun
import Mathlib.Algebra.BigOperators.Intervals

namespace ModeCount.WholeWord
open Finset
open scoped Classical

theorem candidate_count (r a : ℕ) : (words r a).length=r^a := by
  induction a with
  | zero => simp [words]
  | succ a ih => simp [words,List.length_flatMap,List.map_map,Function.comp_def,ih,pow_succ,Nat.mul_comm]

/-- One tick per earlier occurrence in score, and one tick before each
candidate evaluation. The initial score is also charged. -/
theorem labeling_ticks (m r a active : ℕ) :
    let pairs := ∑ i ∈ range m, i
    pairs + active*(words r a).length*(1+pairs) =
      m*(m-1)/2 + active*r^a*(1+m*(m-1)/2) := by
  simp [candidate_count,sum_range_id]

/-- The admissible packet width bounds the word search. Counting the incident
vertices avoids charging candidate searches for arbitrarily many isolates. -/
theorem polynomial_labeling_ticks {m r a : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (edges : Fin m → Edge R C)
    (room : 2^a*(r^a)^2 ≤ m) :
    let active := (univ.filter (incident edges)).card
    let pairs := ∑ i ∈ range m, i
    pairs + active*(words r a).length*(1+pairs) ≤ 4*(m+1)^4 := by
  classical
  let lefts : Finset (R⊕C) := univ.image (fun i => Sum.inl (edges i).1)
  let rights : Finset (R⊕C) := univ.image (fun i => Sum.inr (edges i).2)
  have subset : univ.filter (incident edges) ⊆ lefts ∪ rights := by
    intro x hx
    obtain ⟨i,hi|hi⟩ := (mem_filter.mp hx).2
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
  have count := (card_le_card subset).trans (card_union_le _ _)
  have l : lefts.card ≤ m := by simpa [lefts] using
    (card_image_le (f:=fun i => (Sum.inl (edges i).1 : R⊕C)) (s:=univ))
  have c : rights.card ≤ m := by simpa [rights] using
    (card_image_le (f:=fun i => (Sum.inr (edges i).2 : R⊕C)) (s:=univ))
  have activeBound : (univ.filter (incident edges)).card≤2*m := by omega
  have w2 : (r^a)^2 ≤ m := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a)).trans room
  have w : r^a ≤ m := (Nat.le_self_pow (by decide : 2≠0) _).trans w2
  have pairsBound : (∑ i ∈ range m, i) ≤ m^2 := by
    rw [sum_range_id,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le m _))
  dsimp only
  rw [candidate_count]
  calc _ ≤ m^2 + (2*m)*m*(1+m^2) :=
        Nat.add_le_add pairsBound (Nat.mul_le_mul (Nat.mul_le_mul activeBound w)
          (Nat.add_le_add_left pairsBound _))
       _ ≤ 4*(m+1)^4 := by nlinarith [sq_nonneg m]

private theorem agreement_le {K V : Type*} [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq V]
    (f : V → Option K) (x y : V) : agreement f x y≤Fintype.card K := by
  by_cases h : x=y
  · simp [agreement,h]
  · cases hx : f x <;> cases hy : f y <;>
      simp [agreement,h,hx,hy,Fintype.card_pos, Nat.succ_le_iff] <;> split <;> simp

/-- Every nonnegative partial sum in the pair accumulator is bounded by
the final score, which fits the same integer magnitude bound for every trial. -/
theorem score_magnitude {K R C : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq R] [DecidableEq C] {m : ℕ} (edges : Fin m → Edge R C)
    (f : R → Option K) (g : C → Option K) :
    score edges f g ≤ m^2*(Fintype.card K)^2 := by
  unfold score
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (Fintype.card K)^2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [pow_two]
      exact Nat.mul_le_mul (agreement_le f _ _) (agreement_le g _ _)
    _ = _ := by simp; ring

end ModeCount.WholeWord
