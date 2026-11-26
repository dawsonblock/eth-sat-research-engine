import ModeCount.SparseGroupedWords
import ModeCount.SparseDegreeCutoff

namespace ModeCount.SparseGroupedCount
open Finset SparseQueryValue SparseGroupedWords
open scoped Classical
noncomputable section
variable {I V G H : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

abbrev Inc (ms : I → Finset (Finset V)) := (i : I) × ↥(scope (ms i))
abbrev Rows (ms : I → Finset (Finset V)) := {s : I → Finset V // ∀ i,s i⊆scope (ms i)}

def label (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H) (e : Inc ms) : G×H :=
  (rg e.1,cg e.2.val)

abbrev Block (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H) (b : G×H) :=
  {e : Inc ms // label ms rg cg e=b}

/-- Positions can be listed in any order within each group pair. Every
occurrence belongs to the unique block of its test and variable. -/
def positions {ms : I → Finset (Finset V)} {rg : I → G} {cg : V → H} {size : G×H → ℕ}
    (order : ∀ b, Fin (size b) ≃ Block ms rg cg b) :
    ((b : G×H) × Fin (size b)) ≃ Inc ms :=
  (Equiv.sigmaCongrRight order).trans (Equiv.sigmaFiberEquiv (label ms rg cg))

def rows (ms : I → Finset (Finset V)) (a : Inc ms → Bool) : Rows ms :=
  ⟨fun i => (univ.filter fun v : ↥(scope (ms i)) => a ⟨i,v⟩).map (Function.Embedding.subtype _),
    fun i v hv => by obtain ⟨p,_,rfl⟩ := mem_map.mp hv; exact p.property⟩

theorem in_rows (ms : I → Finset (Finset V)) (a : Inc ms → Bool) (e : Inc ms) :
    e.2.val∈(rows ms a).val e.1 ↔ a e=true := by
  rcases e with ⟨i,v⟩
  simp [rows]

private def rowEquiv (ms : I → Finset (Finset V)) : (Inc ms → Bool) ≃ Rows ms where
  toFun := rows ms
  invFun s e := decide (e.2.val∈s.val e.1)
  left_inv a := by funext e; simp [in_rows]
  right_inv s := by
    apply Subtype.ext
    funext i
    ext v
    by_cases h : v∈scope (ms i)
    · simpa using in_rows ms (fun e => decide (e.2.val∈s.val e.1)) ⟨i,v,h⟩
    · exact iff_of_false (fun m => h ((rows ms _).property i m)) (fun m => h (s.property i m))

def maskEquiv {B : Type*} {size : B → ℕ} {ms : I → Finset (Finset V)}
    (layout : ((b : B) × Fin (size b)) ≃ Inc ms) : Masks size ≃ Rows ms :=
  (Equiv.piCurry (fun b (_ : Fin (size b)) => Bool)).symm.trans
    ((layout.arrowCongr (Equiv.refl _)).trans (rowEquiv ms))

private theorem weight_sum {n : ℕ} (a : Fin n → Bool) :
    weight a=∑ j, if a j then 1 else 0 := by
  let v : List.Vector Bool n := ⟨List.ofFn a,by simp⟩
  have eq := Fin.card_filter_univ_eq_vector_get_eq_count true v
  have atIndex (i : Fin n) : v.get i = a i := by simp [v,List.Vector.get,List.get_eq_getElem]
  simpa [atIndex,weight,v,Finset.sum_boole] using eq.symm

private theorem card_rows (ms : I → Finset (Finset V)) (a : Inc ms → Bool) :
    (∑ i,((rows ms a).val i).card) = ∑ e, if a e then 1 else 0 := by
  rw [Fintype.sum_sigma]
  simp [rows]

private theorem total {B : Type*} [Fintype B] {size : B → ℕ} {ms : I → Finset (Finset V)}
    (layout : ((b : B) × Fin (size b)) ≃ Inc ms) (a : Masks size) :
    (∑ b,weight (a b))=∑ i,((maskEquiv layout a).val i).card := by
  let bits := (fun e : Inc ms => a (layout.symm e).1 (layout.symm e).2)
  change _ = ∑ i, ((rows ms bits).val i).card
  rw [card_rows,←layout.sum_comp (fun e => if bits e then 1 else 0),Fintype.sum_sigma]
  have read (q : (b : B) × Fin (size b)) : bits (layout q)=a q.1 q.2 :=
    congrArg (Sigma.uncurry a) (layout.symm_apply_apply q)
  simp only [read,weight_sum]

/-- Test vertices multiply incidence coefficients. Variable vertices supply
a factor of two for each unselected variable in their own group. -/
def vertexProduct (n : ℕ) (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H)
    (s : I → Finset V) : Jet n :=
  (∏ g, ∏ i ∈ univ.filter (fun i => rg i=g),
      SparseIncidences.coefficient (fun x => storedFactor _ (hits (ms i) x)) (s i)) *
  ∏ h, (2:Jet n)^((univ.filter fun v => cg v=h ∧ ∀ i,v∉s i).card)

private theorem vertices (n : ℕ) (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H) (s : I → Finset V) :
    vertexProduct n ms rg cg s =
    (2:Jet n)^(Fintype.card V-(univ.biUnion s).card) *
      ∏ i,SparseIncidences.coefficient (fun x => storedFactor _ (hits (ms i) x)) (s i) := by
  classical
  let free := univ \ univ.biUnion s
  have counts (h : H) : univ.filter (fun v => cg v=h ∧ ∀ i,v∉s i) =
      free.filter (fun v => cg v=h) := by
    ext v; simp [free,and_comm]
  unfold vertexProduct
  rw [Finset.prod_fiberwise_of_maps_to (fun i _ => mem_univ (rg i))]
  simp_rw [counts]
  rw [prod_pow_eq_pow_sum]
  have eq : (∑ h : H,(free.filter fun v => cg v=h).card)=free.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter free univ cg
  rw [eq,show free = univ \ univ.biUnion s from rfl,card_sdiff_of_subset (subset_univ _),card_univ,mul_comm]

def arrayContraction (n : ℕ) (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H)
    {size : G×H → ℕ} (order : ∀ b, Fin (size b) ≃ Block ms rg cg b)
    (d : Degrees size) : Jet n :=
  ∑ w : Words size d, readWords d w (fun a => vertexProduct n ms rg cg ((maskEquiv (positions order) a).val))

/-- Entire admitted branch, with degree arrays, padded wire sums and the
separate local products. The right side is the number of satisfying assignments. -/
theorem grouped_count (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H)
    {size : G×H → ℕ} (order : ∀ b, Fin (size b) ≃ Block ms rg cg b)
    (k n : ℕ) (enough : Fintype.card V ≤ n) (bound : ∀ i w,w∈ms i → w.card≤k) :
    (storedRead _ (∑ d : Degrees size, if ∑ b,(d b).val ≤ k*(Fintype.card I+2*n)
      then arrayContraction n ms rg cg order d else 0)).val=(models ms).card := by
  classical
  unfold arrayContraction
  rw [grouped_sum,←SparseDegreeCutoff.capped_count ms k n enough bound]
  congr 2
  let layout := positions order
  let K := k*(Fintype.card I+2*n)
  let term := fun s => vertexProduct n ms rg cg s
  trans ∑ s : Rows ms, if ∑ i,(s.val i).card ≤ K then term s.val else 0
  · apply Fintype.sum_equiv (maskEquiv layout)
    intro a; rw [total layout]
  · rw [←sum_subtype (univ.filter fun s : I → Finset V => ∀ i,s i⊆scope (ms i)) (by simp) (fun s => if ∑ i,(s i).card ≤ K then term s else 0)]
    rw [sum_filter,sum_filter]
    apply sum_congr rfl; intro s _
    simp only [term,vertices,K]
    split_ifs <;> rfl

end
end ModeCount.SparseGroupedCount
