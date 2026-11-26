import ModeCount.ReturnedNetwork
import ModeCount.SourceCNF

namespace ModeCount.CNFOrdered
open SourceCNF ReturnedNetwork Finset
open scoped Classical
noncomputable section

/-- Increasing dense wire numbers are exactly the order in which connect
appends ports. This preserves the two occurrences of a parallel pair. -/
def incident {A : Type} [DecidableEq A] {m : ℕ} (side : Fin m → A) (v : A) :=
  (List.finRange m).filter fun e => side e=v

@[simp] theorem incident_iff {A : Type} [DecidableEq A] {m : ℕ} (side : Fin m → A) (v : A) (e : Fin m) :
    e ∈ incident side v ↔ side e=v := by simp [incident,List.mem_finRange]

private theorem once {A : Type} [DecidableEq A] {m : ℕ}
    (vs : List A) (nd : vs.Nodup) (all : ∀ v,v∈vs) (side : Fin m → A) :
    let ws := NetworkEdges.writes vs (incident side)
    (ws.map Prod.fst).Nodup ∧ ws.length=m := by
  let xs := vs.flatMap (incident side)
  have eq : (NetworkEdges.writes vs (incident side)).map Prod.fst=xs := by
    simp [NetworkEdges.writes,xs,List.map_flatMap,List.map_map,Function.comp_def]
  have clean : xs.Nodup := List.nodup_flatMap.mpr ⟨fun _ _ => (List.nodup_finRange _).filter _,
    nd.imp (fun ne e l r => ne (((incident_iff _ _ _).mp l).symm.trans ((incident_iff _ _ _).mp r)))⟩
  have full : xs.toFinset=univ := by
    ext e
    simpa [xs] using (show ∃ v∈vs,side e=v from ⟨side e,all _,rfl⟩)
  dsimp only
  refine ⟨eq ▸ clean,?_⟩
  have sz := congrArg List.length eq
  have card := congrArg Finset.card full
  simpa [List.toFinset_card_of_nodup clean] using
    (show (NetworkEdges.writes vs (incident side)).length=m by
      simp only [List.length_map] at sz
      simpa [sz, List.toFinset_card_of_nodup clean] using card)

structure Order (A : Type) where
  values : List A
  unique : values.Nodup
  all : ∀ a,a∈values

variable {E R C : Type} [DecidableEq R] [DecidableEq C] {m : ℕ}
    (G : Layout E R C) (ids : Fin m ≃ E) (rs : Order R) (cs : Order C)

def ports : R ⊕ C → List (Fin m) :=
  Sum.elim (incident (G.row ∘ ids)) (incident (G.col ∘ ids))

/-- Construct the ordinary ordered-network input and discharge the validator
premises from the complete incidence construction on the two sides. -/
def parent : Parent R C m := by
  let vs := rs.values.map Sum.inl ++ cs.values.map Sum.inr
  have left : vs.filterMap Sum.getLeft?=rs.values := by simp [vs,List.filterMap_map,Function.comp_def]
  have right : vs.filterMap Sum.getRight?=cs.values := by simp [vs,List.filterMap_map,Function.comp_def]
  have hr := once rs.values rs.unique rs.all (G.row ∘ ids)
  have hc := once cs.values cs.unique cs.all (G.col ∘ ids)
  dsimp only at hr hc
  refine ⟨vs,Sum.elim (fun r => rs.values.idxOf r) (fun c => cs.values.idxOf c),
    ports G ids,?_,?_,?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨rs.unique.map Sum.inl_injective,cs.unique.map Sum.inr_injective,
      by simp [List.disjoint_left]⟩
  · rintro (r|c) <;> simp [vs,rs.all,cs.all]
  · simpa only [rowWrites,left,ports,Sum.elim_inl] using hr.1
  · simpa only [colWrites,right,ports,Sum.elim_inr] using hc.1
  · simp only [rowWrites,colWrites,left,right,ports,Sum.elim_inl,Sum.elim_inr,hr.2,hc.2]; omega

end
end ModeCount.CNFOrdered
