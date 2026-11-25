import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

namespace ModeCount.PythonPacketSlot

abbrev Pair := ℕ × ℕ

private def selectBit (v : Pair) (copy rank : ℕ) :=
  if v.1=v.2 then copy.testBit rank else decide (v.2<v.1)

private def writeBit (slot coordinate : ℕ) (b : Bool) := slot ||| (b.toNat <<< coordinate)

/-- Left-to-right slot and copy-rank loop in encode_class_offset. -/
def encode : List Pair → ℕ → ℕ → ℕ → ℕ → ℕ
  | [],_,_,_,slot => slot
  | v::xs,copy,rank,i,slot =>
    encode xs copy (if v.1=v.2 then rank+1 else rank) (i+1)
      (writeBit slot i (selectBit v copy rank))

private theorem next_bound {slot i : ℕ} (h : slot<2^i) (b : Bool) :
    writeBit slot i b < 2^(i+1) := by
  apply Nat.or_lt_two_pow
  · exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · cases b <;> simp [Nat.shiftLeft_eq,pow_succ] <;> positivity

private theorem prefix_bit (xs : List Pair) (copy rank i slot j : ℕ) (hj : j < i) :
    (encode xs copy rank i slot).testBit j=slot.testBit j := by
  induction xs generalizing rank i slot with
  | nil => rfl
  | cons v xs ih =>
    rw [encode,ih _ _ _ (by omega)]
    simp [writeBit,Nat.testBit_or,Nat.testBit_shiftLeft,show ¬(i≤j) by omega]

theorem slot_bound (xs : List Pair) (copy rank i slot : ℕ) (h : slot<2^i) :
    encode xs copy rank i slot < 2^(i+xs.length) := by
  induction xs generalizing rank i slot with
  | nil => simpa [encode] using h
  | cons v xs ih =>
    rw [encode]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (if v.1=v.2 then rank+1 else rank) (i+1) _ (next_bound h (selectBit v copy rank))

def symbol (v : Pair) (b : Bool) := if b then max v.1 v.2 else min v.1 v.2

private theorem at_bit (v : Pair) (copy rank : ℕ) :
    symbol v (selectBit v copy rank)=v.1 ∧ symbol v (!(selectBit v copy rank))=v.2 := by
  rcases lt_trichotomy v.1 v.2 with h|h|h
  · simp [selectBit,symbol,h.ne,not_lt_of_ge h.le,min_eq_left h.le,max_eq_right h.le]
  · simp [symbol,h]
  · simp [selectBit,symbol,h.ne',h,min_eq_right h.le,max_eq_left h.le]

/-- Reading the sorted pair using the written slot bit returns the original
row symbol. Reading its complement returns the original column symbol. -/
theorem labels (xs : List Pair) (copy rank i slot : ℕ) (h : slot<2^i)
    (j : Fin xs.length) :
    let v := xs.get j
    let b := (encode xs copy rank i slot).testBit (i+j.val)
    symbol v b=v.1 ∧ symbol v (!b)=v.2 := by
  induction xs generalizing rank i slot with
  | nil => exact Fin.elim0 j
  | cons v xs ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · dsimp only [Fin.val_zero,Nat.add_zero,List.get_cons_zero,encode]
      rw [prefix_bit xs copy _ (i+1) _ i (Nat.lt_succ_self i)]
      have at_i : (writeBit slot i (selectBit v copy rank)).testBit i=selectBit v copy rank := by
        cases hb : selectBit v copy rank <;>
          simp [writeBit,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow h]
      rw [at_i]; exact at_bit v copy rank
    · simpa [encode,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (if v.1=v.2 then rank+1 else rank) (i+1) _ (next_bound h (selectBit v copy rank)) j

end ModeCount.PythonPacketSlot
