import ModeCount.FilteredChildren
import Mathlib.Data.Fintype.BigOperators

namespace ModeCount.Packet
open Finset

variable {R Row Tag : Type*} [CommSemiring R] [Fintype Row] [DecidableEq Row]
    [Fintype Tag] [DecidableEq Tag]

/-- Enough room for all row choices before pruning and every tuple in the
precision budget after pruning. Exponents larger than the row count have
coefficient zero. The local term does not use an exponent. -/
abbrev Powers (Row Tag : Type*) [Fintype Row] (p : ℕ) :=
  Tag → Fin (max (Fintype.card Row) p + 1)

def powers (p : ℕ) (c : Row → Option Tag) : Powers Row Tag p := fun z =>
  ⟨histogram c (some z), Nat.lt_succ_of_le ((card_le_card (filter_subset _ _)).trans
    (by simp))⟩

/-- The branch none takes the local entry, exactly as choice zero in PacketTensor.entry. -/
def coefficient (p : ℕ) (a : Row → Option Tag → R) (b : Powers Row Tag p) : R :=
  ∑ c ∈ univ.filter (fun c => powers p c = b), ∏ r, a r (c r)

def cost {p : ℕ} (w : Tag → ℕ) (b : Powers Row Tag p) := ∑ z, (b z).val * w z

private theorem choice_substitution (c : Row → Option Tag) (v : Tag → R) (p : ℕ) :
    (∏ r, (c r).elim 1 v) = ∏ z, v z ^ ((powers p c z).val) := by
  classical
  rw [← Finset.prod_fiberwise' univ c (fun o : Option Tag => o.elim 1 v), Fintype.prod_option]
  simp [histogram, powers]

theorem expand (p : ℕ) (a : Row → Option Tag → R) (v : Tag → R) :
    (∏ r, (a r none + ∑ z, a r (some z)*v z)) =
    ∑ b : Powers Row Tag p, coefficient p a b * ∏ z, v z^(b z).val := by
  classical
  have row (r : Row) : a r none + ∑ z, a r (some z)*v z =
      ∑ o : Option Tag, a r o * o.elim 1 v := by simp [Fintype.sum_option]
  simp_rw [row]
  rw [Fintype.prod_sum, ← Finset.sum_fiberwise_of_maps_to (g := powers p) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  rw [coefficient, sum_mul]
  refine sum_congr rfl fun c hc => ?_
  rw [prod_mul_distrib, choice_substitution c v p, (mem_filter.mp hc).2]

theorem coefficient_dvd (base : R) (p : ℕ) (a : Row → Option Tag → R)
    (w : Tag → ℕ) (h : ∀ r z, base^(w z) ∣ a r (some z)) (b : Powers Row Tag p) :
    base^(cost w b) ∣ coefficient p a b := by
  classical
  apply Finset.dvd_sum
  intro c hc
  rw [← (mem_filter.mp hc).2]
  let W : Option Tag → ℕ := fun o => o.elim 0 w
  have he : cost w (powers p c) = ∑ r, W (c r) := by
    rw [← histogram_weight W c, Fintype.sum_option]
    simp [W, cost, powers]
  rw [he, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro r _
  cases hr : c r with
  | none => simp [W]
  | some z => exact h r z

end ModeCount.Packet
