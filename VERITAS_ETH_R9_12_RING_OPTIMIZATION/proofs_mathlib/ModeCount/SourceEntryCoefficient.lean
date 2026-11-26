import ModeCount.SourceEntryLoops
import ModeCount.PacketChoiceCost

namespace ModeCount.SourceEntry
open Packet Finset
open scoped Classical

variable {Row Tag A : Type*} [Fintype Row] [DecidableEq Row] [Fintype Tag] [DecidableEq Tag]
  [CommRing A] {p n m : ℕ} (b : Powers Row Tag p)
  (rows : Fin n ≃ Row) (tags : Fin m ≃ PositiveTags b)

private def digits := (finSuccEquiv m).trans tags.optionCongr
private def decode (c : Fin n → Fin (m+1)) :=
  (rows.arrowCongr (digits b tags)) c
private def full (c : Row → Option (PositiveTags b)) (r : Row) := (c r).map Subtype.val

private theorem readRow (c : Fin n → Fin (m+1)) (r : Fin n) :
    decode b rows tags c (rows r) = digits b tags (c r) := by
  simp [decode,Equiv.arrowCongr]

private theorem match_digit (x : Fin (m+1)) (j : Fin m) :
    (digits b tags x).map Subtype.val = some (tags j).val ↔ x = j.succ := by
  refine Fin.cases ?_ (fun i => ?_) x
  · simp [digits,Ne.symm (Fin.succ_ne_zero j)]
  · simp [digits,Subtype.val_inj]

private theorem hist (c : Fin n → Fin (m+1)) (z : Tag) :
    ((powers p (full b (decode b rows tags c))) z).val =
      ∑ i, if (digits b tags (c i)).map Subtype.val=some z then 1 else 0 := by
  change (univ.filter fun r => full b (decode b rows tags c) r = some z).card = _
  rw [card_filter,← rows.sum_comp]
  simp [full,readRow]

private def countsFit (c : Fin n → Fin (m+1)) :=
  ∀ j : Fin m, counter j.val (List.ofFn (fun i => (c i).val)) 0 = (b (tags j).val).val

private theorem countsFit_iff (c : Fin n → Fin (m+1)) :
    countsFit b tags c ↔ powers p (full b (decode b rows tags c)) = b := by
  have read (j : Fin m) : ((powers p (full b (decode b rows tags c))) (tags j).val).val =
      counter j.val (List.ofFn fun i => (c i).val) 0 := by
    rw [hist,counter_card,card_filter]
    simp_rw [match_digit]
  constructor
  · intro hc; funext z; apply Fin.ext
    by_cases pos : 0 < (b z).val
    · let j := tags.symm ⟨z,pos⟩
      have eq : (tags j).val=z := by simp [j]
      rw [← eq, read]; exact hc j
    · have hz : (b z).val=0 := by omega
      rw [hist,hz]
      apply sum_eq_zero
      intro i _
      cases opt : digits b tags (c i) with
      | none => simp
      | some t =>
        have hne : t.val≠z := by intro h; apply pos; exact h ▸ t.property
        simp [hne]
  · intro he j
    rw [← read,he]

/-- Source loop with digit zero for the constant term and digit j+1 for
the j-th positive targeted mode. Row order and tag order are independent. -/
noncomputable def sourceCoefficient (entry : Row → Option Tag → A) : A :=
  if (∑ j, (b (tags j).val).val) > n then 0 else
    cube (m+1) n (fun c => if countsFit b tags c then
      (List.ofFn fun i => entry (rows i) ((digits b tags (c i)).map Subtype.val)).prod
      else 0)

private theorem total_power : (∑ j, (b (tags j).val).val) = ∑ z, (b z).val := by
  rw [tags.sum_comp (fun t => (b t.val).val)]
  rw [← sum_subtype (p := fun z => 0<(b z).val) (univ.filter fun z => 0<(b z).val)
    (by simp) (fun z => (b z).val),sum_filter]
  apply sum_congr rfl
  intro z _
  split_ifs <;> omega

theorem sourceCoefficient_eq (entry : Row → Option Tag → A) :
    sourceCoefficient b rows tags entry = coefficient p entry b := by
  rw [← rowChoices_eq b entry]
  unfold sourceCoefficient rowChoices
  rw [total_power]
  have card : n = Fintype.card Row := by simpa using Fintype.card_congr rows
  by_cases fit : ∑ z, (b z).val ≤ Fintype.card Row
  · rw [if_neg (by omega : ¬ n < ∑ z, (b z).val), if_pos fit,cube_sum,sum_filter]
    let code := rows.arrowCongr (digits b tags)
    apply Fintype.sum_equiv code
    intro c
    rw [countsFit_iff b rows tags c]
    by_cases matchCounts : powers p (full b (decode b rows tags c)) = b
    · rw [ite_eq_left matchCounts,ite_eq_left (by exact matchCounts),List.prod_ofFn]
      apply Fintype.prod_equiv rows
      intro r
      change entry (rows r) _ = entry (rows r) (full b (decode b rows tags c) (rows r))
      rw [full,readRow]
    · rw [ite_eq_right matchCounts,ite_eq_right (by exact matchCounts)]
  · have exceed : n < ∑ z, (b z).val := by omega
    simp [fit,exceed]

end ModeCount.SourceEntry
