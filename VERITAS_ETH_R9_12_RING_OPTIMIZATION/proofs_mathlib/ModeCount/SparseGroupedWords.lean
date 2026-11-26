import ModeCount.SparseSubsetIndex
import Mathlib.Tactic

namespace ModeCount.SparseGroupedWords
open Finset SparseSubsetIndex
open scoped Classical
noncomputable section
variable {B A : Type*} [Fintype B] [DecidableEq B] [CommSemiring A]

abbrev Masks (size : B → ℕ) := (b : B) → Fin (size b) → Bool
abbrev Degrees (size : B → ℕ) := (b : B) → Fin (size b+1)
abbrev Words (size : B → ℕ) (d : Degrees size) :=
  (b : B) → Fin (2^(ResultLoop.wires ((size b).choose (d b).val)))

def weight {n : ℕ} (bits : Fin n → Bool) : ℕ := (List.ofFn bits).count true

def degrees {size : B → ℕ} (a : Masks size) : Degrees size :=
  fun b => ⟨weight (a b), by
    apply Nat.lt_succ_of_le
    simpa [weight] using (List.count_le_length (l:=List.ofFn (a b)) (a:=true))⟩

private def hit {n : ℕ} (k r : ℕ) (a : Fin n → Bool) : A :=
  if decode n k r = some (List.ofFn a) then 1 else 0

private theorem hits {n : ℕ} (k : Fin (n+1)) (a : Fin n → Bool) :
    (∑ r : Fin (2^(ResultLoop.wires (n.choose k.val))), hit (A:=A) k.val r.val a) =
      if weight a=k.val then 1 else 0 := by
  let f := fun l : List Bool => if l=List.ofFn a then (1:A) else 0
  have read (r : ℕ) : hit (A:=A) k.val r a = ((decode n k.val r).map f).getD 0 := by
    unfold hit
    cases decode n k.val r <;> simp [f]
  have count (ls : List (List Bool)) : (ls.map f).sum = (ls.count (List.ofFn a):A) := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      by_cases eq : l=List.ofFn a <;> simp [f,ih,List.count_cons,eq,add_comm] at *
  rw [←sum_range (f:=fun r => hit (A:=A) k.val r a),show (∑ r ∈ range _,hit (A:=A) k.val r a) = _ from
    sum_congr rfl (fun r _ => read r),wire_sum _ _ _ (Nat.choose_pos (by omega)),count]
  by_cases same : weight a=k.val <;> simp [List.Nodup.count (unique n k.val),membership,weight] at same ⊢ <;> simp [same]

/-- Local binary words are padded to powers of two. A failed decode in any
block annihilates the entire tensor assignment. -/
def readWords {size : B → ℕ} (d : Degrees size) (w : Words size d) (f : Masks size → A) : A :=
  let rd := fun b => decode (size b) (d b).val (w b).val
  if ∀ b,(rd b).isSome then
    f (fun b i => (((rd b).getD [])[i.val]?).getD false)
  else 0

private theorem read_expansion {size : B → ℕ} (d : Degrees size) (w : Words size d) (f : Masks size → A) :
    readWords d w f = ∑ a : Masks size,(∏ b,hit (d b).val (w b).val (a b)) * f a := by
  classical
  let rd := fun b => decode (size b) (d b).val (w b).val
  let a₀ : Masks size := fun b i => (((rd b).getD [])[i.val]?).getD false
  have product (a : Masks size) :
      (∏ b,hit (A:=A) (d b).val (w b).val (a b)) =
        if ∀ b,rd b=some (List.ofFn (a b)) then 1 else 0 := by
    by_cases valid : ∀ b,rd b=some (List.ofFn (a b))
    · rw [if_pos valid]
      exact prod_eq_one (fun b _ => if_pos (valid b))
    · obtain ⟨b,bad⟩ := not_forall.mp valid
      rw [if_neg valid]
      exact prod_eq_zero (mem_univ b) (if_neg bad)
  simp_rw [product,ite_mul,one_mul,zero_mul]
  by_cases valid : ∀ b,(rd b).isSome
  · have uniqueMask (b : B) : rd b=some (List.ofFn (a₀ b)) := by
      obtain ⟨l,eq⟩ := Option.isSome_iff_exists.mp (valid b)
      have member := List.mem_of_getElem? (by simpa [rd,decode_eq] using eq :
        (subsets (size b) (d b).val)[(w b).val]? = some l)
      have len := ((membership ..).mp member).1
      rw [eq]
      congr 1
      apply List.ext_getElem
      · simpa using len
      · intro i hi hj
        simp [a₀,eq,List.getElem?_eq_getElem hi]
    have iffMask (a : Masks size) : (∀ b,rd b=some (List.ofFn (a b))) ↔ a=a₀ := by
      constructor
      · intro h; funext b
        exact List.ofFn_injective (Option.some.inj ((h b).symm.trans (uniqueMask b)))
      · rintro rfl; exact uniqueMask
    simp_rw [iffMask]
    change (if ∀ b,(rd b).isSome then f a₀ else 0)=_
    simp [valid]
  · have none (a : Masks size) : ¬∀ b,rd b=some (List.ofFn (a b)) := by
      intro h; apply valid; intro b; simp [h b]
    change (if ∀ b,(rd b).isSome then f a₀ else 0)=_
    simp [none,valid]

/-- A fixed degree array has exactly the fiber selected by its counts. -/
theorem fiber_sum {size : B → ℕ} (d : Degrees size) (f : Masks size → A) :
    (∑ w : Words size d,readWords d w f) =
      ∑ a : Masks size, if degrees a=d then f a else 0 := by
  classical
  simp_rw [read_expansion]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [←sum_mul,←Fintype.prod_sum (f:=fun b (r : Fin (2^(ResultLoop.wires ((size b).choose (d b).val)))) => hit (A:=A) (d b).val r.val (a b))]
  simp_rw [hits]
  by_cases matchD : degrees a=d
  · have each (b : B) : weight (a b) = (d b).val := congrArg Fin.val (congrFun matchD b)
    simp [matchD,each]
  · have miss : ∃ b, weight (a b) ≠ (d b).val := by
      by_contra! h
      exact matchD (funext fun b => Fin.ext (h b))
    obtain ⟨b,hb⟩ := miss
    rw [if_neg matchD,prod_eq_zero (mem_univ b) (if_neg hb),zero_mul]

/-- Outer cardinality arrays, inner binary word assignments, and zero
padding exactly implement a single degree-capped sum of incidence masks. -/
theorem grouped_sum {size : B → ℕ} (K : ℕ) (f : Masks size → A) :
    (∑ d : Degrees size, if ∑ b,(d b).val ≤ K then ∑ w : Words size d,readWords d w f else 0) =
      ∑ a : Masks size, if ∑ b,weight (a b) ≤ K then f a else 0 := by
  classical
  simp_rw [fiber_sum]
  have step (d : Degrees size) :
      (if ∑ b,(d b).val ≤ K then ∑ a : Masks size, if degrees a=d then f a else 0 else 0) =
       ∑ a : Masks size, if degrees a=d then (if ∑ b,weight (a b) ≤ K then f a else 0) else 0 := by
    by_cases ok : ∑ b,(d b).val ≤ K
    · rw [if_pos ok]
      apply sum_congr rfl; intro a _
      by_cases h : degrees a=d
      · subst d; simp_all [degrees]
      · simp [h]
    · rw [if_neg ok,eq_comm]
      apply sum_eq_zero; intro a _
      by_cases h : degrees a=d
      · subst d; simp_all [degrees]
      · simp [h]
  simp_rw [step]
  rw [sum_comm]
  simp

end
end ModeCount.SparseGroupedWords
