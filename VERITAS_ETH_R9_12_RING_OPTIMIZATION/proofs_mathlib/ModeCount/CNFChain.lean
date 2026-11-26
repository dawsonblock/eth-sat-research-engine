import ModeCount.SourceCNFRecursion
import ModeCount.CNFChainArithmetic

namespace ModeCount.CNFChain
open SourceCNF Creation Hermite Polynomial Finset
open scoped Classical Polynomial

noncomputable section
variable {n : ℕ} {C : Type} [Fintype C] (uses : Fin n → ℕ)
abbrev Port := (v : Fin n) × Fin (uses v)
abbrev Junction := (v : Fin n) × Fin (nodes (uses v))
abbrev Bridge := (v : Fin n) × Fin (nodes (uses v)-1)
abbrev Segment := Port uses ⊕ Bridge uses
abbrev Wire := Segment uses × Bool
abbrev Used := {v : Fin n // 0 < uses v}
abbrev Unused := {v : Fin n // ¬ 0 < uses v}

/-- First two occurrences attach at the left end, last two at the right.
A variable with one, two or three occurrences has a single equality vertex. -/
def attachment (d : ℕ) (j : Fin d) : Fin (nodes d) :=
  ⟨index d j.val, by
    unfold index
    have pos : 0 < nodes d := by simp [nodes,show d≠0 by have := j.isLt; omega]
    have := Nat.min_le_right (j.val-1) (nodes d-1)
    omega⟩

def junction (b : Bridge uses) (right : Bool) : Junction uses :=
  ⟨b.1,⟨b.2.val + right.toNat, by have := b.2.isLt; cases right <;> simp_all <;> omega⟩⟩

def variableOf (e : Wire uses) : Fin n := e.1.elim Sigma.fst Sigma.fst

variable (cl : Port uses → C) (positive : Port uses → Bool)

def row : Wire uses → C ⊕ Junction uses
  | (.inl o,false) => .inl (cl o)
  | (.inl o,true) => .inr ⟨o.1,attachment (uses o.1) o.2⟩
  | (.inr b,side) => .inr (junction uses b side)

def layout : Layout (Wire uses) (C ⊕ Junction uses) (Segment uses) :=
  ⟨row uses cl, Prod.fst, Sum.isLeft, fun e => e.1.elim positive (fun _ => false)⟩

private theorem row_var (e : Wire uses) (j : Junction uses) (h : row uses cl e=.inr j) :
    variableOf uses e=j.1 := by
  obtain ⟨o,s⟩ := e
  cases o with
  | inl o => cases s <;> simp_all [row,variableOf]
             exact congrArg Sigma.fst h
  | inr b => simpa [row,variableOf,junction] using congrArg (Sum.elim (fun _ => b.1) Sigma.fst) h

private theorem wire_used (e : Wire uses) : 0 < uses (variableOf uses e) := by
  obtain ⟨o,s⟩ := e
  cases o with
  | inl o => exact Nat.zero_lt_of_lt o.2.isLt
  | inr b =>
    change 0 < uses b.1
    have := b.2.isLt
    by_contra! h
    simp [show uses b.1=0 by omega,nodes] at this

local notation "G" => layout uses cl positive

private theorem linked_var {e f : Wire uses} (h : linked G e f) :
    variableOf uses e=variableOf uses f := by
  rcases h with hc | ⟨hr,he⟩
  · exact congrArg (Sum.elim Sigma.fst Sigma.fst) hc
  · change row uses cl e = row uses cl f at hr
    change (row uses cl e).isLeft = false at he
    cases eq : row uses cl e with
    | inl r => simp [eq] at he
    | inr j => exact (row_var _ _ _ _ eq).trans (row_var _ _ _ _ (hr.symm.trans eq)).symm

/-- Canonical representative is the equality-side wire of the first occurrence. -/
def seed (v : Used uses) : Wire uses := (.inl ⟨v.val,⟨0,v.property⟩⟩,true)

private theorem same_row {e f : Wire uses} {j : Junction uses}
    (he : row uses cl e=.inr j) (hf : row uses cl f=.inr j) :
    componentOf G e=componentOf G f := by
  apply Quotient.sound
  apply Relation.EqvGen.rel
  exact Or.inr ⟨he.trans hf.symm,by change (row uses cl e).isLeft=false; simp [he]⟩

private theorem halves (b : Segment uses) (l r : Bool) :
    componentOf G (b,l)=componentOf G (b,r) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-- Walk backwards along consecutive internal edges. Distinct variables
remain separated; every equality wire of one variable reaches its first port. -/
private theorem to_seed (v : Used uses) (k : ℕ) (hk : k < nodes (uses v.val))
    (e : Wire uses) (he : row uses cl e=.inr ⟨v.val,⟨k,hk⟩⟩) :
    componentOf G e=componentOf G (seed uses v) := by
  induction k generalizing e with
  | zero => apply same_row uses cl positive he; simp [seed,row,attachment,index]
  | succ k ih =>
    let b : Bridge uses := ⟨v.val,⟨k,by omega⟩⟩
    have left : row uses cl (.inr b,false)=.inr ⟨v.val,⟨k,by omega⟩⟩ := rfl
    have right : row uses cl (.inr b,true)=.inr ⟨v.val,⟨k+1,hk⟩⟩ := rfl
    exact (same_row uses cl positive he right).trans
      ((halves uses cl positive (.inr b) true false).trans (ih (by omega) _ left))

private theorem every_wire (e : Wire uses) :
    componentOf G e=componentOf G (seed uses ⟨variableOf uses e,wire_used uses e⟩) := by
  obtain ⟨o,side⟩ := e
  cases o with
  | inl o =>
    exact (halves uses cl positive (.inl o) side true).trans
      (to_seed uses cl positive ⟨o.1,Nat.zero_lt_of_lt o.2.isLt⟩ _ (attachment _ o.2).isLt _ rfl)
  | inr b =>
    exact to_seed uses cl positive ⟨b.1,wire_used uses (.inr b,side)⟩ _ (junction uses b side).2.isLt _ rfl

/-- Derive the bijection from the equality-chain construction itself. -/
def names : Component G ≃ Used uses where
  toFun := Quotient.lift (fun e => ⟨variableOf uses e,wire_used uses e⟩) (by
    intro e f h
    apply Subtype.ext
    induction h with
    | rel _ _ h => exact linked_var uses cl positive h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)
  invFun := fun v => componentOf G (seed uses v)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ e => exact (every_wire uses cl positive e).symm
  right_inv _ := rfl

def satisfies (x : Fin n → Bool) := ∀ c, ∃ o, cl o=c ∧ x o.1=positive o

private theorem clause_iff (x : Fin n → Bool) :
    clausesHold G (fun e => x (variableOf uses e)) ↔ satisfies uses cl positive x := by
  constructor
  · intro h c
    obtain ⟨⟨seg,side⟩,hr,ok⟩ := h (.inl c) rfl
    cases seg with
    | inl o =>
      cases side with
      | false => exact ⟨o,Sum.inl.inj hr,ok⟩
      | true => cases hr
    | inr b => cases hr
  · intro h r hr
    cases r with
    | inr j => cases hr
    | inl c =>
      obtain ⟨o,ho,ok⟩ := h c
      exact ⟨(.inl o,false),congrArg Sum.inl ho,ok⟩

def splitVars : Used uses ⊕ Unused uses ≃ Fin n := Equiv.sumCompl (fun v => 0 < uses v)

def models : {x : Used uses ⊕ Unused uses → Bool //
    clausesHold G (fun e => x (.inl (names uses cl positive (componentOf G e))))} ≃
    {x : Fin n → Bool // satisfies uses cl positive x} where
  toFun x := ⟨x.val ∘ (splitVars uses).symm, (clause_iff uses cl positive _).mp (by
    have identify (e : Wire uses) : (splitVars uses).symm (variableOf uses e) =
        Sum.inl (names uses cl positive (componentOf G e)) :=
      (splitVars uses).symm_apply_eq.mpr rfl
    simpa only [Function.comp_apply,identify] using x.property)⟩
  invFun x := ⟨x.val ∘ splitVars uses,(clause_iff uses cl positive x.val).mpr x.property⟩
  left_inv x := by apply Subtype.ext; funext v; simp [Function.comp_def]
  right_inv x := by apply Subtype.ext; funext v; simp [Function.comp_def]

theorem integer_count :
    recover ((network G).contract % 2^(n+1)) (Fintype.card (Unused uses)) (n+1) =
      Nat.card {x : Fin n → Bool // satisfies uses cl positive x} := by
  have total : Fintype.card (Used uses)+Fintype.card (Unused uses)=n := by
    simpa using Fintype.card_congr (splitVars uses)
  have h := exact_count (U:=Unused uses) G (names uses cl positive)
  dsimp only at h
  rw [total] at h
  exact h.trans (Nat.card_congr (models uses cl positive))

end
end ModeCount.CNFChain
