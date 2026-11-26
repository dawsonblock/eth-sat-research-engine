import ModeCount.SourceEntryCoefficient
import Mathlib.Data.List.NodupEquivFin

namespace ModeCount.SourceEntry
open Packet
open scoped Classical

variable {G : Type*} [DecidableEq G] {Rows Tags : G → Type*}
    [∀ g, Fintype (Rows g)] {p h : ℕ}
    (b : ∀ g, Powers (Rows g) (Tags g) p) (s : G)
    (order : Fin h ≃ Σ g, Tags g)

/-- The runtime first discards zero powers and then selects modes with this target. -/
def selected := (List.finRange h).filter fun i =>
  decide (0 < (b (order i).1 (order i).2).val ∧ (order i).1 = s)

/-- Indexing the positive targeted modes in their filtered order is a bijection
onto exactly the formal modes needed by coefficient extraction. -/
noncomputable def selectedOrder : Fin (selected b s order).length ≃ PositiveTags (b s) := by
  let toSlot (z : PositiveTags (b s)) : {i // i ∈ selected b s order} :=
    ⟨order.symm ⟨s,z.val⟩, by
      simp only [selected,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
      let raw : Σ g, Tags g := ⟨s,z.val⟩
      let active := fun idx : (Σ g, Tags g) => 0 < (b idx.1 idx.2).val ∧ idx.1=s
      change active (order (order.symm raw))
      rw [order.apply_symm_apply]
      exact ⟨z.property,rfl⟩⟩
  have bij : Function.Bijective toSlot := by
    constructor
    · intro x y hxy
      have eq := congrArg (fun v => order v.val) hxy
      apply Subtype.ext
      simpa [toSlot] using eq
    · intro ⟨i,hi⟩
      have hmem : 0 < (b (order i).1 (order i).2).val ∧ (order i).1=s := by
        simpa [selected] using hi
      obtain ⟨⟨g,t⟩,hv⟩ := (show ∃ v, order i=v from ⟨_,rfl⟩)
      rw [hv] at hmem
      obtain ⟨positive,rfl⟩ := hmem
      refine ⟨⟨t,positive⟩,Subtype.ext ?_⟩
      exact order.symm_apply_eq.mpr hv.symm
  exact (List.Nodup.getEquiv _ ((List.nodup_finRange h).filter _)).trans
    (Equiv.ofBijective toSlot bij).symm

end ModeCount.SourceEntry
