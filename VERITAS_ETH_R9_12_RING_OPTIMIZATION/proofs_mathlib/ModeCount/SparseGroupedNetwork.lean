import ModeCount.SparseGroupedCount
import ModeCount.BaseRoot
import ModeCount.CNFNumbering

namespace ModeCount.SparseGroupedNetwork
open Finset SparseGroupedWords SparseGroupedCount SparseQueryValue CNFOrdered
open scoped Classical
noncomputable section

variable {I V G H : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
variable (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H) {size : G×H → ℕ}
    (order : ∀ b, Fin (size b) ≃ Block ms rg cg b)

def touch : G ⊕ H → G×H → Prop
  | .inl g,b => b.1=g
  | .inr h,b => b.2=h

private def width (d : Degrees size) (b : G×H) := ResultLoop.wires ((size b).choose (d b).val)
abbrev Wire (d : Degrees size) := (b : G×H) × Fin (ResultLoop.wires ((size b).choose (d b).val))

private def graph (d : Degrees size) : SourceCNF.Layout (Wire d) G H :=
  ⟨fun e => e.1.1,fun e => e.1.2,fun _ => false,fun _ => false⟩

private def wordEquiv {m : ℕ} (d : Degrees size) (ids : Fin m ≃ Wire d) :
    (Fin m → Bool) ≃ Words size d :=
  (ids.arrowCongr (Equiv.refl Bool)).trans ((Equiv.piCurry (fun b (_ : Fin (width d b)) => Bool)).trans
    (Equiv.piCongrRight fun b => (PacketAddress.bits (width d b)).symm))

private def decoded (d : Degrees size) (w : Words size d) (b : G×H) :=
  SparseSubsetIndex.decode (size b) (d b).val (w b).val

private def mask (d : Degrees size) (w : Words size d) : Masks size :=
  fun b i => (((decoded d w b).getD [])[i.val]?).getD false

private def sides (n : ℕ) (v : G⊕H) (s : I → Finset V) : Jet n :=
  match v with
  | .inl g => ∏ i ∈ univ.filter (fun i => rg i=g),
      SparseIncidences.coefficient (fun x => storedFactor n (hits (ms i) x)) (s i)
  | .inr h => (2 : Jet n)^((univ.filter fun v => cg v=h ∧ ∀ i,v∉s i).card)

private def localValue (n : ℕ) (d : Degrees size) (v : G⊕H) (w : Words size d) : Jet n := by
  classical
  exact if ∀ b,touch v b → (decoded d w b).isSome then
    sides ms rg cg n v ((maskEquiv (positions order) (mask d w)).val) else 0

private theorem membership {a : Masks size} (i : I) (v : V) (hv : v∈scope (ms i)) :
    let e : Inc ms := ⟨i,v,hv⟩
    let p := (positions order).symm e
    v∈(maskEquiv (positions order) a).val i ↔ a p.1 p.2=true :=
  in_rows ms _ ⟨i,v,hv⟩

private theorem local_ext (n : ℕ) (d : Degrees size) (v : G⊕H) (a b : Words size d)
    (agree : ∀ t,touch v t → a t=b t) :
    localValue ms rg cg order n d v a=localValue ms rg cg order n d v b := by
  classical
  have parsed (t) (hit : touch v t) : decoded d a t=decoded d b t := by simp [decoded,agree t hit]
  have good : (∀ t,touch v t → (decoded d a t).isSome) ↔
      ∀ t,touch v t → (decoded d b t).isSome := by
    constructor <;> intro h t ht
    · rw [←parsed t ht]; exact h t ht
    · rw [parsed t ht]; exact h t ht
  unfold localValue
  by_cases ok : ∀ t,touch v t → (decoded d a t).isSome
  case neg => rw [if_neg ok,if_neg (fun h => ok (good.mpr h))]
  rw [if_pos ok,if_pos (good.mp ok)]
  let selected := fun w : Words size d => ((maskEquiv (positions order) (mask d w)).val)
  have loc (i : I) (x : V) (ht : touch v (rg i,cg x)) :
      x∈selected a i ↔ x∈selected b i := by
    by_cases hx : x∈scope (ms i)
    · rw [show x∈selected a i ↔ _ from membership ms rg cg order (a:=mask d a) i x hx,
          show x∈selected b i ↔ _ from membership ms rg cg order (a:=mask d b) i x hx]
      let e : Inc ms := ⟨i,x,hx⟩
      let p := (positions order).symm e
      change mask d a p.1 p.2=true ↔ mask d b p.1 p.2=true
      have hit : touch v p.1 := ht
      simp only [mask,parsed p.1 hit]
    · exact iff_of_false
        (fun h => hx ((maskEquiv (positions order) (mask d a)).property i h))
        (fun h => hx ((maskEquiv (positions order) (mask d b)).property i h))
  cases v with
  | inl g =>
    apply prod_congr rfl; intro i hi
    have eq : selected a i=selected b i := by ext x; exact loc i x (mem_filter.mp hi).2
    exact congrArg (SparseIncidences.coefficient _) eq
  | inr h =>
    change (2:Jet n)^(univ.filter (fun x => cg x=h ∧ ∀ i,x∉selected a i)).card =
      (2:Jet n)^(univ.filter (fun x => cg x=h ∧ ∀ i,x∉selected b i)).card
    apply congrArg (fun u : Finset V => (2:Jet n)^u.card)
    ext x
    simp only [mem_filter,mem_univ,true_and]
    constructor <;> rintro ⟨hx,empty⟩ <;> refine ⟨hx,fun i m => empty i ?_⟩
    · exact (loc i x hx).mpr m
    · exact (loc i x hx).mp m

private theorem assembled (n : ℕ) (d : Degrees size) (w : Words size d) :
    (∏ v,localValue ms rg cg order n d v w)=
      readWords d w (fun a => vertexProduct n ms rg cg ((maskEquiv (positions order) a).val)) := by
  classical
  by_cases valid : ∀ b,(decoded d w b).isSome
  · have each (v : G⊕H) : ∀ b,touch v b → (decoded d w b).isSome := fun b _ => valid b
    change _ = if ∀ b,(decoded d w b).isSome then _ else _
    rw [if_pos valid,Fintype.prod_sum_type]
    simp only [localValue,if_pos (each _)]
    rfl
  · obtain ⟨b,bad⟩ := not_forall.mp valid
    have miss : ¬∀ t,touch (Sum.inl b.1 : G⊕H) t → (decoded d w t).isSome :=
      fun h => bad (h b rfl)
    change _ = if ∀ b,(decoded d w b).isSome then _ else _
    rw [if_neg valid]
    apply prod_eq_zero (mem_univ (Sum.inl b.1 : G⊕H))
    exact if_neg miss

/-- Callback receives only the ordered port list. A missing unrelated wire
gets a default bit; locality proves independence from every such default. -/
def entry {m : ℕ} (n : ℕ) (d : Degrees size) (ids : Fin m ≃ Wire d)
    (v : G⊕H) (bits : List Bool) : Jet n :=
  let ports := CNFOrdered.ports (graph d) ids v
  let x := fun e : Fin m => (bits[ports.idxOf e]?).getD false
  localValue ms rg cg order n d v (wordEquiv d ids x)

private theorem entry_correct {m : ℕ} (n : ℕ) (d : Degrees size) (ids : Fin m ≃ Wire d)
    (rs : Order G) (cs : Order H) (v : G⊕H) (x : Fin m → Bool) :
    entry ms rg cg order n d ids v (((parent (graph d) ids rs cs).ports v).map x)=
      localValue ms rg cg order n d v (wordEquiv d ids x) := by
  classical
  apply local_ext
  intro b incident
  apply (PacketAddress.bits (width d b)).injective
  change (PacketAddress.bits _ ((PacketAddress.bits _).symm _))=PacketAddress.bits _ ((PacketAddress.bits _).symm _)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  funext j
  let e := ids.symm (⟨b,j⟩ : Wire d)
  let ps := CNFOrdered.ports (graph d) ids v
  change ((ps.map x)[ps.idxOf e]?).getD false=x e
  have mem : e∈ps := by
    cases v with
    | inl g =>
      apply (incident_iff _ _ _).mpr
      simpa [graph,Function.comp_def,e,touch] using incident
    | inr h =>
      apply (incident_iff _ _ _).mpr
      simpa [graph,Function.comp_def,e,touch] using incident
  simp [List.getElem?_idxOf mem]

/-- Invoke the recursive root on the grouped network of a specific array. -/
def recursiveArray {m : ℕ} (n : ℕ) (d : Degrees size) (ids : Fin m ≃ Wire d)
    (rs : Order G) (cs : Order H) (s K : ℕ) (hs : 2 ≤ s) (fits : m ≤ K*s) (strong : Bool) : Jet n :=
  BaseRoot.contract (p:=n+1) (parent (graph d) ids rs cs) (entry ms rg cg order n d ids)
    s K hs (Nat.zero_lt_succ _) fits strong

theorem recursive_array_correct {m : ℕ} (n : ℕ) (d : Degrees size) (ids : Fin m ≃ Wire d)
    (rs : Order G) (cs : Order H) (s K : ℕ) (hs : 2 ≤ s) (fits : m ≤ K*s) (strong : Bool) :
    recursiveArray ms rg cg order n d ids rs cs s K hs fits strong=arrayContraction n ms rg cg order d := by
  classical
  unfold recursiveArray arrayContraction
  rw [BaseRoot.exact_contraction _ _ _ _ _ (Nat.zero_lt_succ _)]
  unfold BaseRoot.direct
  apply Fintype.sum_equiv (wordEquiv d ids)
  intro x
  simp_rw [entry_correct]
  apply assembled

end
end ModeCount.SparseGroupedNetwork
