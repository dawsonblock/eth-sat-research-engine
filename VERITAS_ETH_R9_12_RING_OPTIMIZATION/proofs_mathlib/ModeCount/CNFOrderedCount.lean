import ModeCount.CNFOrderedLayout
import ModeCount.OrderedRoot
import ModeCount.CNFReadback

namespace ModeCount.CNFOrdered
open Packet SourceCNF Creation Hermite Polynomial Finset ReturnedNetwork
open scoped Classical Polynomial
noncomputable section

def equalBits : List Bool → Prop
  | [] => True
  | h::tail => ∀ b∈tail, b=h

private theorem equal_iff (bs : List Bool) : equalBits bs ↔ ∀ a∈bs, ∀ b∈bs, a=b := by
  cases bs with
  | nil => simp [equalBits]
  | cons h tl =>
    constructor
    · intro same a ha b hb
      have one (c : Bool) (hc : c ∈ h::tl) : c=h := (List.mem_cons.mp hc).elim id (same c)
      exact (one a ha).trans (one b hb).symm
    · intro all b hb
      exact all b (by simp [hb]) h (by simp)

def signedHit (bits signs : List Bool) : Prop := ∃ p ∈ bits.zip signs, p.1=p.2

variable {E R C : Type} [Fintype E] [Fintype R] [Fintype C] [DecidableEq E] [DecidableEq R] [DecidableEq C]
    {m : ℕ} (G : Layout E R C) (ids : Fin m ≃ E) (rs : Order R) (cs : Order C)

def entry (S : Type) [CommSemiring S] (v : R ⊕ C) (bits : List Bool) : S :=
  let ok := match v with
    | .inl r => if G.clause r then signedHit bits ((ports G ids v).map (G.positive ∘ ids))
      else equalBits bits
    | .inr _ => equalBits bits
  if ok then 1 else 0

private theorem eq_at {A : Type} [DecidableEq A] (side : E → A) (v : A) (x : Fin m → Bool) :
    equalBits ((incident (side ∘ ids) v).map x) ↔
    ∀ e f : {e // side e=v}, x (ids.symm e.val)=x (ids.symm f.val) := by
  rw [equal_iff]
  constructor
  · intro h e f
    apply h
    · exact List.mem_map.mpr ⟨_,(incident_iff _ _ _).mpr (by simp [Function.comp_def,e.property]),rfl⟩
    · exact List.mem_map.mpr ⟨_,(incident_iff _ _ _).mpr (by simp [Function.comp_def,f.property]),rfl⟩
  · intro h a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    simpa using h ⟨ids i,(incident_iff _ _ _).mp hi⟩ ⟨ids j,(incident_iff _ _ _).mp hj⟩

private theorem hit_at (r : R) (x : Fin m → Bool) :
    let ps := incident (G.row ∘ ids) r
    signedHit (ps.map x) (ps.map (G.positive ∘ ids)) ↔
      ∃ e : {e // G.row e=r}, x (ids.symm e.val)=G.positive e.val := by
  simp only [signedHit,List.zip_map',List.mem_map,exists_exists_and_eq_and]
  constructor
  · rintro ⟨i,hi,bit⟩
    exact ⟨⟨ids i,(incident_iff _ _ _).mp hi⟩,by simpa using bit⟩
  · rintro ⟨⟨e,he⟩,hit⟩
    exact ⟨ids.symm e,(incident_iff _ _ _).mpr (by simp [Function.comp_def,he]),by simpa using hit⟩

/-- Evaluate every returned ordered clause and equality predicate at its
incident bits. Reindex the wire assignment once, including parallel wires. -/
theorem assembled {F : twoIntegral[X]} (ell : ℕ) :
    (∑ x, ReturnedRecovery.weight (parent G ids rs cs) (entry G ids (RingUV F ell)) x x) =
      ((network G).contract : RingUV F ell) := by
  let assign := ids.arrowCongr (Equiv.refl Bool)
  rw [←cast_contract G (RingUV F ell)]
  unfold ChildNetwork.contract
  apply Fintype.sum_equiv assign
  intro x
  unfold ReturnedRecovery.weight
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro r _
    change entry G ids (RingUV F ell) (.inl r) ((incident (G.row ∘ ids) r).map x) =
      ↑(if rowOK G r (fun e => x (ids.symm e.val)) then 1 else 0 : ℕ)
    cases tag : G.clause r
    · simp [entry,ports,tag,rowOK,eq_at ids,Nat.cast_ite]
    · simp [entry,ports,tag,rowOK,hit_at G ids,Nat.cast_ite]
  · apply prod_congr rfl
    intro c _
    change entry G ids (RingUV F ell) (.inr c) ((incident (G.col ∘ ids) c).map x) =
      ↑(if colOK G c (fun e => x (ids.symm e.val)) then 1 else 0 : ℕ)
    simp [entry,ports,colOK,eq_at ids,Nat.cast_ite]

/-- The public ordered root evaluates the encoded graph in the working ring
for every dense numbering and every numbering of descendants. -/
theorem ordered_contraction {p s K : ℕ} (hp : 0<p) (sz : m≤K*s) {f : ℤ[X]}
    (mf : f.Monic) (pos : 0<f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree=↑(4*(s-1).size : ℕ))
    (num : (U : Input (integralPolynomial f) 1) → Numbering U) (strong : Bool) :
    OrderedRoot.contract (p:=p) (parent G ids rs cs) (entry G ids _) s K mf pos irr degree
      (ell:=1) (by decide) num strong sz =
      reduceUV (reduceScalar p) (integralPolynomial f) 1 ((network G).contract : RingUV _ 1) := by
  rw [OrderedRoot.contract_correct _ _ _ _ mf pos irr degree _ num strong hp sz,assembled]

end
end ModeCount.CNFOrdered
