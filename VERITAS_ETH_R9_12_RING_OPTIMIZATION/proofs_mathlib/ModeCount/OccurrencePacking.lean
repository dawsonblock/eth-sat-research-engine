import ModeCount.CanonicalPacket
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

namespace ModeCount.CanonicalPacket
open PythonPacketSlot
open Finset
variable {m : ℕ} (labels : Fin m → List Pair)

def bucket (xs : List Pair) := (List.finRange m).filter (fun e => labels e=xs)
def offset (e : Fin m) := (bucket labels (labels e)).idxOf e
def address (e : Fin m) := encodeAddress (labels e) (offset labels e)

theorem offset_in_class (e : Fin m) : offset labels e < (bucket labels (labels e)).length := by
  apply List.idxOf_lt_length_iff.mpr
  simp [bucket]

/-- Enumeration of the edges in their original wire order gives different
addresses to different occurrences, including parallel wires in one class. -/
theorem real_wire_injection : Function.Injective (address labels) := by
  intro x y h
  obtain ⟨eq,eqrank⟩ := occurrence_injective h
  have hx : x∈bucket labels (labels y) := by simp [bucket,eq]
  have hy : y∈bucket labels (labels y) := by simp [bucket]
  unfold offset at eqrank
  rw [eq] at eqrank
  have pos : (⟨_,List.idxOf_lt_length_iff.mpr hx⟩ : Fin (bucket labels (labels y)).length) =
      ⟨_,List.idxOf_lt_length_iff.mpr hy⟩ := Fin.ext eqrank
  have same := congrArg (bucket labels (labels y)).get pos
  simpa [List.idxOf_get] using same

theorem copies_dvd_width (xs : List Pair) : copies xs ∣ 2^xs.length := by
  apply pow_dvd_pow
  exact List.countP_le_length

theorem key_in_range (xs : List Pair) {H n : ℕ} (aligned : 2^xs.length ∣ H) (bound : n<H) :
    (encodeAddress xs n).2.1 < H/copies (pattern xs) ∧ (encodeAddress xs n).2.2<2^xs.length := by
  rw [copies_pattern]
  constructor
  · change n/copies xs < H/copies xs
    obtain ⟨blocks,h⟩ := (copies_dvd_width xs).trans aligned
    have pos : 0<copies xs := by unfold copies; positivity
    rw [h,Nat.mul_div_cancel_left _ pos,Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
    simpa [h] using bound
  · simpa [encodeAddress] using slot_bound xs (n%copies xs) 0 0 0 (by decide)

/-- Each legal packet slot has exactly one original directed class and padded
offset. H is an aligned height. Real edges occupy a subset of these addresses. -/
theorem padded_bijection (width H : ℕ) (aligned : 2^width ∣ H) :
    Function.Bijective (fun x : {x : List Pair × ℕ // x.1.length=width ∧ x.2<H} =>
      (⟨encodeAddress x.val.1 x.val.2,by
        refine ⟨?_,?_,?_,?_⟩
        · simpa [encodeAddress,pattern] using x.property.1
        · intro v hv
          obtain ⟨u,_,rfl⟩ := List.mem_map.1 hv
          exact min_le_max
        · exact (key_in_range x.val.1 (by rw [x.property.1]; exact aligned) x.property.2).1
        · simpa [x.property.1] using (key_in_range x.val.1 (by rw [x.property.1]; exact aligned) x.property.2).2⟩ :
      {z : List Pair × ℕ × ℕ // z.1.length=width ∧ (∀ v∈z.1,v.1≤v.2) ∧
        z.2.1 < H/copies z.1 ∧ z.2.2 < 2^width})) := by
  constructor
  · intro x y eq
    obtain ⟨h1,h2⟩ := occurrence_injective (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext h1 h2)
  · rintro ⟨⟨ps,packet,slot⟩,len,valid,block,sl⟩
    change ps.length=width at len
    subst width
    let data := decodeAddress (ps,packet,slot)
    have roundtrip := right_inverse ps packet slot valid sl
    have back : pattern data.1=ps := congrArg Prod.fst roundtrip
    have length : data.1.length=ps.length := by simpa [pattern] using congrArg List.length back
    have cp : 0<copies ps := by unfold copies; positivity
    have low := (unpack_full ps slot valid sl).2.1
    change packet < H/copies ps at block
    have cap := Nat.mul_le_mul_right (copies ps) (Nat.succ_le_of_lt block)
    have fits := cap.trans (Nat.div_mul_le_self H (copies ps))
    rw [Nat.succ_mul] at fits
    exact ⟨⟨data,length,by change packet*copies ps+(unpack ps slot).2<H; omega⟩,Subtype.ext roundtrip⟩

end ModeCount.CanonicalPacket
