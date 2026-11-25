import ModeCount.ConstructedChild
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange

namespace ModeCount.ChildWireNumbering
open Packet
abbrev Half (m : ℕ) := Fin m ⊕ Fin m

def halves (m : ℕ) : List (Half m) :=
  (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

theorem halves_nodup (m : ℕ) : (halves m).Nodup := by
  rw [halves,List.nodup_append]
  refine ⟨(List.nodup_finRange m).map Sum.inl_injective,
    (List.nodup_finRange m).map Sum.inr_injective,?_⟩
  intro x hx y hx' heq
  obtain ⟨a,_,rfl⟩ := List.mem_map.1 hx
  obtain ⟨b,_,h⟩ := List.mem_map.1 hx'
  cases heq.trans h.symm

variable {m : ℕ} {G : Type*} [DecidableEq G] (label : Half m → G) (g : G)

def ordered := (halves m).filter (fun h => label h=g)

theorem retained (x : Half m) : x∈ordered label g ↔ label x=g := by
  cases x <;> simp [ordered,halves]

def wireEquiv : Fin (ordered label g).length ≃ {x // label x=g} :=
  (List.Nodup.getEquiv (ordered label g) ((halves_nodup m).filter _)).trans
    (Equiv.subtypeEquivRight (retained label g))

theorem edge_id (x : {x // label x=g}) :
    ((wireEquiv label g).symm x).val = (ordered label g).idxOf x.val := by
  let j := (wireEquiv label g).symm x
  have hx : (ordered label g).get j = x.val := congrArg Subtype.val ((wireEquiv label g).apply_symm_apply x)
  rw [← hx]
  exact (((halves_nodup m).filter _).idxOf_getElem j j.isLt).symm

/-- Transporting each original and packet port through the dense dictionary
preserves contraction for arbitrary entries, including repeated endpoint pairs. -/
theorem contraction {V P R : Type*} [CommSemiring R] [Fintype V] [Fintype P]
    (H : ChildNetwork {x // label x=g} V P R) :
    (∑ bits : Fin (ordered label g).length → Bool,
      (∏ v, H.oldEntry v (fun e => bits ((wireEquiv label g).symm e.val))) *
       ∏ k, H.packetEntry k (fun e => bits ((wireEquiv label g).symm e.val))) = H.contract := by
  apply Fintype.sum_equiv ((wireEquiv label g).arrowCongr (Equiv.refl Bool))
  intro bits
  rfl

end ModeCount.ChildWireNumbering
