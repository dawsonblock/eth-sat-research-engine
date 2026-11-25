import ModeCount.RecursiveContraction

namespace ModeCount.Creation
open Packet RawLayout Finset Polynomial Hermite
open scoped Classical Polynomial

variable {F : twoIntegral[X]} {ell : ℕ} {T : Input F ell}

private def originalPorts (v : T.V ⊕ T.Q) :=
  match v with
  | .inl r => {e // T.graph.vertex e=r}
  | .inr c => {e // T.graph.packet e=c}

private def rawPort {v : T.V ⊕ T.Q} (e : T.E ⊕ T.E) (h : originalVertex T.graph e=v) :
    originalPorts v := by
  subst v
  cases e with
  | inl x => exact ⟨x,rfl⟩
  | inr x => exact ⟨x,rfl⟩

private def restore : (v : T.V ⊕ T.Q) → originalPorts v → T.E ⊕ T.E
  | .inl _, x => .inl x.val
  | .inr _, x => .inr x.val

private theorem restore_port (v : T.V ⊕ T.Q) (e) (h : originalVertex T.graph e=v) :
    restore v (rawPort e h)=e := by subst v; cases e <;> rfl

/-- Inherited vertices retain at most their original number of occurrences. -/
theorem grouped_degree (groups : T.V ⊕ T.Q → Fin 64) (g : Fin 64)
    (v : {v // groups v=g}) (delta : ℕ)
    (rows : ∀ r, Fintype.card {e // T.graph.vertex e=r}≤delta)
    (cols : ∀ c, Fintype.card {e // T.graph.packet e=c}≤delta) :
    Fintype.card {e // groupedVertex T.graph groups g e=v}≤delta := by
  classical
  letI : Fintype (originalPorts (T:=T) v.val) := by
    cases v with | mk v hv => cases v <;> dsimp [originalPorts] <;> infer_instance
  let castPort := fun (e : {e // groupedVertex T.graph groups g e=v}) =>
    rawPort (T:=T) e.val.val (congrArg Subtype.val e.property)
  have inj : Function.Injective castPort := by
    intro e f eq
    have he := congrArg (restore (T:=T) v.val) eq
    change restore _ (rawPort _ _) = restore _ (rawPort _ _) at he
    apply Subtype.ext; apply Subtype.ext
    exact (restore_port (T:=T) v.val e.val.val (congrArg Subtype.val e.property)).symm.trans
      (he.trans (restore_port (T:=T) v.val f.val.val (congrArg Subtype.val f.property)))
  apply (Fintype.card_le_of_injective _ inj).trans
  obtain ⟨v,hv⟩ := v
  cases v with
  | inl r => exact rows r
  | inr c => exact cols c

/-- New packet vertices have one row slot and one column slot per address.
Injectivity counts parallel wires separately. -/
theorem packet_degree (D : Active T) (rg cg : T.E → Fin 64) (g : Fin 64) (k : D.P) :
    Fintype.card {e : {e // label rg cg e=g} // halfPacket D.packet e.val=k} ≤ 2*2^D.a := by
  classical
  let code : T.E ⊕ T.E → Bool × Fin (2^D.a) :=
    Sum.elim (fun e => (false,D.slot e)) (fun e => (true,D.slot e))
  let S := {e : {e // label rg cg e=g} // halfPacket D.packet e.val=k}
  let enc (e : S) := code e.val.val
  have inj : Function.Injective enc := by
    rintro ⟨⟨e,he⟩,hk⟩ ⟨⟨f,hf⟩,hl⟩ eq
    apply Subtype.ext; apply Subtype.ext
    cases e <;> cases f <;> simp_all [enc,code,halfPacket]
    all_goals apply D.injective; exact Prod.ext (hk.trans hl.symm) eq
  simpa using Fintype.card_le_of_injective enc inj

end ModeCount.Creation
