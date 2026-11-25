import ModeCount.PythonOdometer
import ModeCount.Multiplicity
import ModeCount.PointChildren

namespace ModeCount.PythonOdometer
open Finset Real

/-- Within a weight layer distinct flat indices have distinct remainders.
If channels=0 the range is empty; no runtime division takes place. -/
theorem weight_count (c f p k : ℕ) : (weights c f p).count k ≤ c := by
  by_cases hc : c=0
  · simp [weights,hc]
  let ids := List.range (c*(p-f))
  let layer := ids.filter (fun j => slotWeight j c f = k)
  have countEq : (weights c f p).count k = layer.length := by
    rw [weights,List.count_eq_countP,List.countP_eq_length_filter,List.filter_map,List.length_map]
    rfl
  have nd := (List.nodup_range (n:=c*(p-f))).filter (fun j => decide (slotWeight j c f=k))
  have inj : (layer.map (· % c)).Nodup := by
    apply nd.map_on
    intro x hx y hy eq
    have xw := of_decide_eq_true (List.mem_filter.1 hx).2
    have yw := of_decide_eq_true (List.mem_filter.1 hy).2
    rw [slotWeight_eq] at xw yw
    have hdiv : x/c=y/c := by omega
    have xsum := Nat.mod_add_div x c
    have ysum := Nat.mod_add_div y c
    rw [eq,hdiv] at xsum
    omega
  have sub : (layer.map (· % c)).toFinset ⊆ range c := by
    intro j hj
    obtain ⟨v,_,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hc))
  rw [countEq,← List.length_map (f := (· % c)),←List.toFinset_card_of_nodup inj]
  simpa using card_le_card sub

/-- Counts all emitted vectors with padded channels, including zero factors.
The bound permits either first-weight convention. -/
theorem padded_tuple_count {c f p M D : ℕ} {u C : ℝ} (hf : 0<f) (hp : 0<p)
    (hm : c*D ≤ 6*M) (hD : 0<D) (hu : 0<u) (hC : 0≤C)
    (hprec : (p:ℝ)*u ≤ C*M*D) :
    ((enum (weights c f p) p).length : ℝ) ≤ exp (2*π*√C*M/√u) := by
  by_cases hc : c=0
  · simp [weights,hc,enum,hp]; positivity
  refine (length_enum_le (slots_positive c f p hf) (Nat.pos_of_ne_zero hc)
    (weight_count c f p) hp).trans (exp_le_exp.2 ?_)
  have hmD : (c:ℝ)*D ≤ 6*M := by exact_mod_cast hm
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hM : (0:ℝ)≤M := Nat.cast_nonneg _
  have hmp : 2*(c:ℝ)*p/3 ≤ (2*√C*M/√u)^2 := by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt hC,sq_sqrt hu.le,le_div_iff₀ hu]
    have h1 := mul_le_mul_of_nonneg_left hprec (Nat.cast_nonneg c)
    have h2 := mul_le_mul_of_nonneg_left hmD (show (0:ℝ)≤C*M by positivity)
    nlinarith
  have hroot := (sqrt_le_sqrt hmp).trans_eq (sqrt_sq (by positivity))
  calc π * √(2 * (c:ℝ) * p / 3) ≤ π * (2 * √C * M / √u) := by gcongr
       _ = 2 * π * √C * M / √u := by ring

end ModeCount.PythonOdometer

namespace ModeCount.Packet
open Finset
variable {R E G P : Type*} [CommSemiring R] [Fintype E] [DecidableEq E]
  [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
  {Rows Tags : G → P → Type*} [∀ g k, Fintype (Rows g k)] [∀ g k, DecidableEq (Rows g k)]
  [∀ g k, Fintype (Tags g k)] [∀ g k, DecidableEq (Tags g k)]

/-- This is the source moment in a packet recipe: sum over the column
occurrences in the tile. A positive exponent on an empty tile annihilates
the complete product of contracted children for every tensor assignment. -/
theorem empty_source_product (label : E → G) (old : ∀ g, Bits label g → R)
    (entry : ∀ g k, Bits label g → Rows g k → Option (Tags g k) → R)
    (owner : ∀ g k, Tags g k → G)
    {Cols : ∀ g k, Tags g k → Type*} [∀ g k z, Fintype (Cols g k z)]
    (readCol : ∀ g k z, Cols g k z → Bits label (owner g k z) → R)
    (p : ℕ) (b : Tuple Rows Tags p) (t : G) (k : P) (z : Tags t k)
    (empty : IsEmpty (Cols t k z)) (positive : (b t k z).val ≠ 0) :
    (∏ s, childValue label old entry owner
      (fun g j v y => ∑ c, readCol g j v c y) p b s) = 0 := by
  classical
  letI := empty
  apply Finset.prod_eq_zero (mem_univ (owner t k z))
  apply Finset.sum_eq_zero
  intro y _
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (mem_univ k)
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (mem_univ t)
  apply Finset.prod_eq_zero (mem_univ z)
  simp [atSource,positive]

end ModeCount.Packet
