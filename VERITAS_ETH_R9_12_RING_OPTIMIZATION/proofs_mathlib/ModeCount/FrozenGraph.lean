import ModeCount.RawDeformation
import ModeCount.RawLayout

namespace ModeCount.Creation
open Finset Packet RawLayout Hermite
open scoped Classical Polynomial

variable {E V Q G : Type*} [Fintype E] [DecidableEq E] [Fintype V] [Fintype Q]
    [Fintype G] [DecidableEq G] {F : twoIntegral[X]} {ell : ℕ}

variable (H : ChildNetwork E V Q (RingUV F ell)) (groups : V ⊕ Q → G)

def originalVertex : E ⊕ E → V ⊕ Q := Sum.elim (Sum.inl ∘ H.vertex) (Sum.inr ∘ H.packet)
def rowGroup (e : E) := groups (.inl (H.vertex e))
def columnGroup (e : E) := groups (.inr (H.packet e))

def groupedVertex (g : G) (e : {e // label (rowGroup H groups) (columnGroup H groups) e = g}) :
    {v // groups v = g} :=
  ⟨originalVertex H e.val, by obtain ⟨e,h⟩ := e; cases e <;> exact h⟩

/-- Transport the incident ports of an original vertex into its child.
The type retains the original port identity also on repeated endpoints. -/
def groupedEntry (g : G) (v : {v // groups v = g})
    (bits : {e // groupedVertex H groups g e = v} → Bool) : RingUV F ell :=
  match v with
  | ⟨.inl r,hr⟩ => H.oldEntry r (fun e =>
      bits ⟨⟨Sum.inl e.val, by change groups (.inl (H.vertex e.val)) = g; rw [e.property,hr]⟩,
        Subtype.ext (congrArg Sum.inl e.property)⟩)
  | ⟨.inr c,hc⟩ => H.packetEntry c (fun e =>
      bits ⟨⟨Sum.inr e.val, by change groups (.inr (H.packet e.val)) = g; rw [e.property,hc]⟩,
        Subtype.ext (congrArg Sum.inr e.property)⟩)

/-- The old-vertex factors in the child construction are exactly the
entries of this same graph, for every pair of endpoint assignments. -/
theorem grouped_weight (y x : E → Bool) :
    (∏ g, oldProduct (label (rowGroup H groups) (columnGroup H groups))
      (groupedVertex H groups) (groupedEntry H groups) g
      (groupBits _ (Sum.elim y x) g)) = tensorWeight H y x := by
  let entry : V ⊕ Q → RingUV F ell := Sum.elim
    (fun v => H.oldEntry v (partitionBits H.vertex v y))
    (fun k => H.packetEntry k (partitionBits H.packet k x))
  change (∏ g, ∏ v : {v // groups v = g}, _) = _
  trans ∏ v : V ⊕ Q, entry v
  · rw [← Fintype.prod_fiberwise groups entry]
    apply prod_congr rfl
    intro g _
    apply prod_congr rfl
    rintro ⟨v,h⟩ _
    cases v <;> rfl
  · rw [Fintype.prod_sum_type]
    rfl

end ModeCount.Creation
