import ModeCount.PacketEntries
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ModeCount.Packet
open Finset
open scoped Classical

variable {Row Tag R : Type*} [Fintype Row] [DecidableEq Row] [Fintype Tag] [DecidableEq Tag]
  [CommSemiring R] {p : ℕ} (b : Powers Row Tag p)

abbrev PositiveTags := {z : Tag // 0<(b z).val}

private def fullChoice (c : Row → Option (PositiveTags b)) : Row → Option Tag :=
  fun r => (c r).map Subtype.val

private theorem full_inj : Function.Injective (fullChoice (Row:=Row) b) := by
  intro c d eq
  funext r
  have h := congrFun eq r
  change (c r).map Subtype.val=(d r).map Subtype.val at h
  cases hc : c r <;> cases hd : d r <;> simp_all
  exact Subtype.ext h

private theorem supports (c : Row → Option Tag) (hb : powers p c=b) (r : Row) (z : Tag)
    (atRow : c r=some z) : 0<(b z).val := by
  rw [←hb]
  change 0<(univ.filter (fun v => c v=some z)).card
  exact card_pos.mpr ⟨r,by simp [atRow]⟩

private theorem covers (c : Row → Option Tag) (hc : powers p c=b) :
    ∃ d : Row → Option (PositiveTags b), fullChoice b d=c := by
  let d := fun r => (c r).pmap (fun z h => (⟨z,h⟩ : PositiveTags b))
    (fun z hz => supports b c hc r z (by simpa using hz))
  refine ⟨d,?_⟩
  funext r
  simp [fullChoice,d,Option.map_pmap]

/-- Computing only the powers explicitly present in the tuple, as in the
packet-entry loop, gives the full formal coefficient. -/
theorem positive_tag_coefficient (a : Row → Option Tag → R) :
    coefficient p a b =
      ∑ c ∈ univ.filter (fun c : Row → Option (PositiveTags b) => powers p (fullChoice b c)=b),
        ∏ r, a r (fullChoice b c r) := by
  classical
  symm
  unfold coefficient
  refine Finset.sum_bij (fun c _ => fullChoice b c) ?_ ?_ ?_ ?_
  · intro c hc; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩
  · intro c _ d _ eq; exact full_inj b eq
  · intro c hc
    obtain ⟨d,hd⟩ := covers b c (mem_filter.mp hc).2
    refine ⟨d,mem_filter.mpr ⟨mem_univ _,?_⟩,hd⟩
    rw [hd]; exact (mem_filter.mp hc).2
  · intros; rfl

/-- The executable rejects a requested degree above the number of rows before
enumerating one constant or positive-tag choice per row. -/
noncomputable def rowChoices (a : Row → Option Tag → R) : R :=
  if ∑ z, (b z).val ≤ Fintype.card Row then
    ∑ c ∈ univ.filter (fun c : Row → Option (PositiveTags b) => powers p (fullChoice b c)=b),
      ∏ r, a r (fullChoice b c r)
  else 0

theorem rowChoices_eq (a : Row → Option Tag → R) : rowChoices b a = coefficient p a b := by
  classical
  unfold rowChoices
  split_ifs with h
  · exact (positive_tag_coefficient b a).symm
  · symm
    unfold coefficient
    apply sum_eq_zero
    intro c hc
    exfalso
    apply h
    rw [← (mem_filter.mp hc).2]
    let wt : Option Tag → ℕ := Option.elim' 0 (fun _ => 1)
    have bound := histogram_weight wt c
    rw [Fintype.sum_option] at bound
    change ∑ z, histogram c (some z) ≤ Fintype.card Row
    calc ∑ z, histogram c (some z) = ∑ r, wt (c r) := by simpa [wt] using bound
         _ ≤ ∑ _r : Row, 1 := sum_le_sum (fun r _ => by cases hh : c r <;> simp [wt])
         _ = _ := by simp

/-- With nonzero powers the arity guard in PacketTensor.entry bounds the
full Cartesian loop, including the rows rejected by its histogram check. -/
theorem packet_choice_count (L : ℕ) (rows : Fintype.card Row≤L)
    (feasible : ∑ z, (b z).val ≤ Fintype.card Row) :
    Fintype.card (Row → Option (PositiveTags b)) ≤ (L+1)^L := by
  classical
  have pos : Fintype.card (PositiveTags b) ≤ ∑ z, (b z).val := by
    change Fintype.card {z : Tag // 0<(b z).val} ≤ _
    rw [Fintype.card_subtype,card_eq_sum_ones]
    calc ∑ _z ∈ univ.filter (fun z => 0<(b z).val), 1
            ≤ ∑ z ∈ univ.filter (fun z => 0<(b z).val), (b z).val :=
              sum_le_sum (fun z hz => (mem_filter.mp hz).2)
         _ ≤ ∑ z, (b z).val := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  simp only [Fintype.card_fun,Fintype.card_option]
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) rows)

end ModeCount.Packet
