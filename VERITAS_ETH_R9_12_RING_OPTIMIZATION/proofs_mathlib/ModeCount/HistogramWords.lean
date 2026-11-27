import ModeCount.PacketChoiceCost
import Mathlib.Algebra.MvPolynomial.Coeff

/-! Exact cardinality of the row assignments for one requested coefficient.
Every symbol, including the constant term, is counted. -/
namespace ModeCount.Packet
open Finset MvPolynomial
open scoped Classical

variable {Row Tag : Type*} [Fintype Row] [DecidableEq Row] [Fintype Tag] [DecidableEq Tag]

/-- The coefficient of a product with every row coefficient set to one counts
words of the given histogram. The second expression for it is the multinomial theorem. -/
theorem histogram_word_count (d : Tag →₀ ℕ) :
    (univ.filter (fun c : Row → Tag => ∀ z, histogram c z = d z)).card =
      if d.sum (fun _ m => m) = Fintype.card Row then d.multinomial else 0 := by
  classical
  let wordDegree (c : Row → Tag) := ∑ r, Finsupp.single (c r) 1
  have evalDigit (c : Row → Tag) (z : Tag) : wordDegree c z = histogram c z := by
    simp only [wordDegree,histogram,Finsupp.finsetSum_apply,Finsupp.single_apply,card_filter]
  have expansion : ((∑ z : Tag, X z : MvPolynomial Tag ℕ) ^ Fintype.card Row) =
      ∑ c : Row → Tag, monomial (wordDegree c) 1 := by
    calc _ = ∏ _r : Row, (∑ z : Tag, X z : MvPolynomial Tag ℕ) := by simp
         _ = ∑ c : Row → Tag, ∏ r, X (c r) := Fintype.prod_sum _
         _ = _ := by
           apply sum_congr rfl; intro c _
           exact (monomial_sum_one univ (fun r => Finsupp.single (c r) 1)).symm
  have sums := coeff_sum_X_pow_of_fintype (R:=ℕ) d (Fintype.card Row)
  rw [expansion,coeff_sum] at sums
  simp only [Nat.cast_id] at sums
  rw [← sums,card_filter]
  apply sum_congr rfl
  intro c _
  rw [coeff_monomial]
  have matchDegree : wordDegree c = d ↔ ∀ z, histogram c z = d z := by
    rw [DFunLike.ext_iff]; simp_rw [evalDigit]
  simp [matchDegree]

/-- The number of zero symbols is forced by the positive exponents. This
identifies full histogram enumeration with the packet coefficient on every row table. -/
theorem histogram_coefficient_eq {R : Type*} [CommSemiring R] {p : ℕ}
    (b : Powers Row Tag p) (entry : Row → Option Tag → R) :
    (∑ c ∈ univ.filter (fun c : Row → Option Tag =>
      histogram c none = Fintype.card Row - ∑ z, (b z).val ∧
      ∀ z, histogram c (some z) = (b z).val), ∏ r, entry r (c r)) = coefficient p entry b := by
  classical
  unfold coefficient
  congr 1
  ext c
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact funext fun z => Fin.ext (h.2 z)
  · intro h
    have hz (z : Tag) : histogram c (some z) = (b z).val := congrArg Fin.val (congrFun h z)
    refine ⟨?_,hz⟩
    have eq := histogram_weight (fun _ : Option Tag => 1) c
    rw [Fintype.sum_option] at eq
    simp [hz] at eq
    omega

end ModeCount.Packet
