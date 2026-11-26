import ModeCount.TannerGreedy

namespace ModeCount.TannerLayout
open Finset TannerChecks TannerWalsh TannerGreedy
open scoped Classical
noncomputable section
variable {l d m c : ℕ}

theorem unpack (bits start k : ℕ) (i : Fin k) :
    ((bits >>> start) &&& (2^k-1)).testBit i.val = bits.testBit (start+i.val) := by
  simp [i.isLt]

private theorem decode_bit (w : Word l) (i : Fin l) :
    ((PacketAddress.bits l).symm w).val.testBit i.val=w i :=
  congrFun ((PacketAddress.bits l).apply_symm_apply w) i

theorem xor_address (u v : Word l) :
    ((PacketAddress.bits l).symm (TannerWalsh.xor u v)).val =
      ((PacketAddress.bits l).symm u).val ^^^ ((PacketAddress.bits l).symm v).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases h : i<l
  · exact (decode_bit _ ⟨i,h⟩).trans (by simp only [←decode_bit u ⟨i,h⟩,←decode_bit v ⟨i,h⟩,TannerWalsh.xor])
  · have hi := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
    have off (w : Word l) := Nat.testBit_eq_false_of_lt (((PacketAddress.bits l).symm w).isLt.trans_le hi)
    simp only [off,Bool.false_xor]

/-- At a right vertex Python computes (v XOR shift[j])*d+j, then discards
indices at or beyond m. The domain Fin m implements exactly this cutoff. -/
theorem mask_bit (room : m≤2^l*d) (s : Fin d → Word l) (side : Bool) (u : Word l)
    (r : Ports d) (i : Fin m) :
    i∈mask room s side u r ↔ ∃ j∈r,i.val =
      (if side then ((PacketAddress.bits l).symm u).val ^^^ ((PacketAddress.bits l).symm (s j)).val
       else ((PacketAddress.bits l).symm u).val)*d+j.val := by
  have addr (j : Fin d) : (address l d (port s side u j)).val =
      (if side then ((PacketAddress.bits l).symm u).val ^^^ ((PacketAddress.bits l).symm (s j)).val
       else ((PacketAddress.bits l).symm u).val)*d+j.val := by
    have h (w : Word l) : (address l d (w,j)).val=((PacketAddress.bits l).symm w).val*d+j.val := by
      simpa only [Equiv.apply_symm_apply] using address_value ((PacketAddress.bits l).symm w) j
    cases side <;> simp [port,h,xor_address]
  simp only [mask,pull,mem_filter,mem_univ,true_and,mem_map,←addr]
  have eq : (address l d (retained l d m room i)).val=i.val := by simp [retained]
  constructor
  · rintro ⟨j,hj,h⟩; exact ⟨j,hj,h ▸ eq.symm⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨j,hj,(address l d).injective (Fin.ext (h.symm.trans eq.symm))⟩

theorem row_width (room : m≤2^l*d) (s : Fin d → Word l) (side : Bool) (u : Word l)
    (r : Ports d) : (mask room s side u r).card ≤ d := by
  let f := retained l d m room
  have sub : (mask room s side u r).map f ⊆ r.map (port s side u) := by
    intro e h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hi).2
  have le := card_le_card sub
  simp only [card_map] at le
  exact le.trans (by simpa using card_le_univ r)

theorem row_count (room : m≤2^l*d) (s : Fin d → Word l) (R : Fin c → Ports d) :
    (initial s R room).length=2*2^l*c := by
  simp [initial,List.length_flatMap,Nat.mul_comm,Nat.mul_left_comm,two_mul,Nat.mul_add]

end
end ModeCount.TannerLayout
