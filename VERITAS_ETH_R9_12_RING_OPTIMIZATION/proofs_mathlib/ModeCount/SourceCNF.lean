import ModeCount.ConstructedChild
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

namespace ModeCount.SourceCNF
open Packet Finset
open scoped Classical

/-- Each Boolean wire has its own identity; signs live at clause ports. -/
structure Layout (E R C : Type*) where
  row : E → R
  col : E → C
  clause : R → Bool
  positive : E → Bool

variable {E R C : Type*} (G : Layout E R C)

def linked (e f : E) : Prop :=
  G.col e = G.col f ∨ G.row e = G.row f ∧ G.clause (G.row e) = false

abbrev Component := Quotient (Relation.EqvGen.setoid (linked G))

def componentOf (e : E) : Component G := Quotient.mk _ e

def clausesHold (x : E → Bool) : Prop :=
  ∀ r, G.clause r = true → ∃ e, G.row e = r ∧ x e = G.positive e

def consistent (x : E → Bool) : Prop := ∀ e f, linked G e f → x e = x f

private theorem constantOn (x : E → Bool) (h : consistent G x) (e f : E)
    (p : Relation.EqvGen (linked G) e f) : x e = x f := by
  induction p with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The quotient gives an inverse to extending an assignment across all equality
wires. It works for chains, subdivisions, repeated endpoints and isolated components. -/
noncomputable def modelEquiv :
    {x : E → Bool // consistent G x ∧ clausesHold G x} ≃
    {y : Component G → Bool // clausesHold G (y ∘ componentOf G)} where
  toFun x := ⟨Quotient.lift x.val (constantOn G x.val x.property.1), x.property.2⟩
  invFun y := ⟨y.val ∘ componentOf G, ⟨fun e f h =>
    congrArg y.val (Quotient.sound (Relation.EqvGen.rel e f h)), y.property⟩⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext c
    induction c using Quotient.inductionOn
    rfl

def rowOK (r : R) (bits : {e // G.row e = r} → Bool) : Prop :=
  (G.clause r = true → ∃ e, bits e = G.positive e.val) ∧
  (G.clause r = false → ∀ e f, bits e = bits f)

def colOK (c : C) (bits : {e // G.col e = c} → Bool) : Prop :=
  ∀ e f, bits e = bits f

noncomputable def network : ChildNetwork E R C ℕ :=
  ⟨G.row, G.col, fun r x => if rowOK G r x then 1 else 0,
    fun c x => if colOK G c x then 1 else 0⟩

private theorem local_iff (x : E → Bool) :
    ((∀ r, rowOK G r (partitionBits G.row r x)) ∧
      ∀ c, colOK G c (partitionBits G.col c x)) ↔ consistent G x ∧ clausesHold G x := by
  constructor
  · rintro ⟨rows,cols⟩
    constructor
    · intro e f h
      rcases h with hc | ⟨hr,he⟩
      · exact cols (G.col f) ⟨e,hc⟩ ⟨f,rfl⟩
      · exact (rows (G.row e)).2 he ⟨e,rfl⟩ ⟨f,hr.symm⟩
    · intro r hr
      obtain ⟨e,he⟩ := (rows r).1 hr
      exact ⟨e.val,e.property,he⟩
  · rintro ⟨h,sat⟩
    constructor
    · intro r
      constructor
      · intro hr
        obtain ⟨e,he,hy⟩ := sat r hr
        exact ⟨⟨e,he⟩,hy⟩
      · intro hr e f
        exact h e f (.inr ⟨e.property.trans f.property.symm,(congrArg G.clause e.property).trans hr⟩)
    · intro c e f
      exact h e f (.inl (e.property.trans f.property.symm))

/-- Direct natural-number tensor contraction counts satisfying assignments on
the actual connected equality components, one per common value. -/
theorem contract_eq_models [Fintype E] [DecidableEq E] [Fintype R] [Fintype C] :
    (network G).contract = Nat.card {y : Component G → Bool // clausesHold G (y ∘ componentOf G)} := by
  classical
  rw [← Nat.card_congr (modelEquiv G), Nat.card_eq_fintype_card]
  unfold ChildNetwork.contract network
  simp only [Fintype.prod_boole]
  have term (x : E → Bool) :
      (if ∀ r, rowOK G r (partitionBits G.row r x) then 1 else 0) *
      (if ∀ c, colOK G c (partitionBits G.col c x) then 1 else 0) =
      (if consistent G x ∧ clausesHold G x then 1 else 0 : ℕ) := by
    simp only [← local_iff G x]
    split_ifs <;> simp_all
  simp_rw [term]
  simp [Fintype.card_subtype]

/-- A bijective naming of the actual components associates each common wire
value to one occurring DIMACS variable; all unused variables are independently free. -/
noncomputable def declaredEquiv {A U : Type*} (name : Component G ≃ A) :
    {x : A ⊕ U → Bool // clausesHold G (fun e => x (.inl (name (componentOf G e))))} ≃
      {y : Component G → Bool // clausesHold G (y ∘ componentOf G)} × (U → Bool) where
  toFun x := (⟨fun c => x.val (.inl (name c)), x.property⟩, fun u => x.val (.inr u))
  invFun x := ⟨Sum.elim (x.1.val ∘ name.symm) x.2, by
    simpa [Function.comp_def] using x.1.property⟩
  left_inv x := by apply Subtype.ext; funext a; cases a <;> simp
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext a
      simp
    · rfl

theorem all_declared_models [Fintype E] [DecidableEq E] [Fintype R] [Fintype C]
    {A U : Type*} [Fintype U] (name : Component G ≃ A) :
    Nat.card {x : A ⊕ U → Bool // clausesHold G (fun e => x (.inl (name (componentOf G e))))} =
      (network G).contract * 2^(Fintype.card U) := by
  rw [Nat.card_congr (declaredEquiv (U := U) G name), Nat.card_prod, contract_eq_models]
  simp [Nat.card_eq_fintype_card]

/-- The same clause and equality tensors at any coefficient precision. -/
noncomputable def castNetwork (S : Type*) [CommSemiring S] : ChildNetwork E R C S where
  vertex := G.row
  packet := G.col
  oldEntry := fun r x => ((network G).oldEntry r x : S)
  packetEntry := fun c x => ((network G).packetEntry c x : S)

theorem cast_contract (S : Type*) [CommSemiring S] [Fintype E] [DecidableEq E]
    [Fintype R] [Fintype C] :
    (castNetwork G S).contract = ((network G).contract : S) := by
  simp [castNetwork, ChildNetwork.contract, network, Nat.cast_sum, Nat.cast_prod]

/-- Unsigned representative read by the fixed-density executor, after restoring
the unused declared variables. -/
def recover (word unused precision : ℕ) := ((word <<< unused) % (1 <<< precision))

theorem recover_exact (n used unused count : ℕ) (hn : used + unused = n)
    (bound : count ≤ 2 ^ used) :
    recover (count % 2^(n+1)) unused (n+1) = count * 2^unused := by
  have room : 2^n < 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
  have full : count * 2^unused ≤ 2^n := by
    rw [← hn, pow_add]
    exact Nat.mul_le_mul_right _ bound
  have hcount : count ≤ 2^n := bound.trans (Nat.pow_le_pow_right (by decide) (by omega))
  simp [recover, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (hcount.trans_lt room),
    Nat.mod_eq_of_lt (full.trans_lt room)]

/-- End-to-end integer recovery from the residue of the actual tensor network.
The connected components have exactly the names of the occurring variables. -/
theorem exact_count [Fintype E] [DecidableEq E] [Fintype R] [Fintype C]
    {A U : Type*} [Fintype A] [Fintype U] (name : Component G ≃ A) :
    let n := Fintype.card A + Fintype.card U
    recover ((network G).contract % 2^(n+1)) (Fintype.card U) (n+1) =
      Nat.card {x : A ⊕ U → Bool // clausesHold G (fun e => x (.inl (name (componentOf G e))))} := by
  classical
  dsimp only
  rw [all_declared_models G name]
  apply recover_exact _ (Fintype.card A) _ _ rfl
  rw [contract_eq_models]
  letI := Fintype.ofEquiv A name.symm
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_congr name])

end ModeCount.SourceCNF
