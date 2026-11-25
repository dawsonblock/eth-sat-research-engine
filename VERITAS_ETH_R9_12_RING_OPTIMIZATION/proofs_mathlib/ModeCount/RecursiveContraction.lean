import ModeCount.ParentFromChildren
import ModeCount.ChildLift
import ModeCount.ChildDecrease
import ModeCount.NewtonArrays
import ModeCount.LeafLoop

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet RawLayout
open scoped Classical Polynomial

private noncomputable def reduceAnswer (p : ℕ) (x : ℚ) : Residue p :=
  if h : x ∈ twoIntegral then reduceScalar p ⟨x,h⟩ else 0

private theorem reduceAnswer_correct (p : ℕ) (x : ℚ) (b : twoIntegral)
    (h : ∃ e ∈ twoIntegral, x-b.val = (2:ℚ)^p*e) :
    reduceAnswer p x = reduceScalar p b := by
  obtain ⟨e,he,h⟩ := h
  let δ : twoIntegral := 2^p * ⟨e,he⟩
  have hx : x=(δ+b).val := by change x=(2:ℚ)^p*e+b.val; linarith
  rw [hx,reduceAnswer,dif_pos (δ+b).property]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply Ideal.mem_span_singleton.mpr
  exact ⟨⟨e,he⟩, by change δ+b-b=δ; abel⟩

variable {F : twoIntegral[X]} {ell : ℕ}

/-- The wire, row and column types are retained across recursive calls. -/
structure Input (F : twoIntegral[X]) (ell : ℕ) where
  E : Type
  V : Type
  Q : Type
  [edges : Fintype E]
  [rows : Fintype V]
  [columns : Fintype Q]
  graph : ChildNetwork E V Q (RingUV F ell)
  p : ℕ
  depth : ℕ := 0

attribute [instance] Input.edges Input.rows Input.columns
noncomputable def Input.wires (T : Input F ell) := Fintype.card T.E
noncomputable def Input.direct (T : Input F ell) :=
  reduceUV (reduceScalar T.p) F ell T.graph.contract

/-- Read local entries at the target precision while enumerating wire words. -/
noncomputable def Input.leaf (T : Input F ell) : Working F ell T.p :=
  LeafLoop.run (mapNetwork T.graph (reduceUV (reduceScalar T.p) F ell))
    (Fintype.equivFin T.E) (Fintype.equivFin (T.V ⊕ T.Q)).symm

theorem Input.leaf_eq (T : Input F ell) : T.leaf = T.direct := by
  rw [Input.leaf, LeafLoop.run_eq, contract_map, Input.direct]

/-- Conditions used by the active constructor. The decrease follows from
directed-class loads and the padded inventory for the graph being visited. -/
structure Active (T : Input F ell) where
  a : ℕ
  u : ℕ
  positive : 0<u
  depthBound : u≤a
  sizeBound : u≤T.wires
  P : Type
  [packets : Fintype P]
  packet : T.E → P
  slot : T.E → Fin (2^a)
  injective : Function.Injective (fun e => (packet e,slot e))
  labels : T.V ⊕ T.Q → Fin a → Fin 64
  Hpad : ℕ
  loadBound : ∀ γ, load (TensorGraph.mk T.graph.vertex T.graph.packet) univ
    (fun v => labels (.inl v)) (fun k => labels (.inr k)) γ ≤ Hpad
  inventory : Fintype.card P * 2^a = Hpad * Fintype.card (Fin a → Fin 64)^2
  packing : Fintype.card P * 2^a ≤ 3*T.wires
  layout : ∀ t ∈ grid (a+1) (2^a), 0 < taper u (height T.wires u) t →
    NodeLayout T.graph (Fin 64) a (nodeIndex a t) (nodePrecision T.wires a u T.p t) packet slot
  groupLabel : ∀ t ht ha v, (layout t ht ha).groups v = labels v ⟨(layout t ht ha).i,(layout t ht ha).active⟩

attribute [instance] Active.packets

variable {T : Input F ell}

private noncomputable def liftEntry (F : twoIntegral[X]) (ell p : ℕ) (x : Working F ell p) :=
  (reduceUV_surjective (reduceScalar p) Ideal.Quotient.mk_surjective F ell x).choose

private theorem liftEntry_section (F : twoIntegral[X]) (ell p : ℕ) :
    Function.RightInverse (liftEntry F ell p) (reduceUV (reduceScalar p) F ell) :=
  fun x => (reduceUV_surjective (reduceScalar p) Ideal.Quotient.mk_surjective F ell x).choose_spec

/-- Child inputs use lifts at their creation precision. Numerical correctness
is independent of the choice of representatives. -/
noncomputable def childInput {E V P : Type} [Fintype E] [Fintype V] [Fintype P]
    (depth p : ℕ) (H : ChildNetwork E V P (Working F ell p)) : Input F ell :=
  {E := E, V := V, Q := P, graph := mapNetwork H (liftEntry F ell p), p := p, depth := depth}

private theorem child_direct {E V P : Type} [Fintype E] [Fintype V] [Fintype P]
    (depth p : ℕ) (H : ChildNetwork E V P (Working F ell p)) (dec : DecidableEq E) :
    (childInput depth p H).direct =
      @ChildNetwork.contract E V P _ _ _ dec _ _ H := by
  have eq : dec = (fun x y : E => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  rw [eq]
  exact @contraction_of_lift (RingUV F ell) (Working F ell p) E V P _
    (fun x y : E => Classical.propDecidable (x=y)) _ _ _ _ _ _ (liftEntry_section F ell p) H

theorem Active.child_wire_bound (D : Active T) (t ht ha) (g : Fin 64) :
    let N := D.layout t ht ha
    32 * Fintype.card {e : T.E ⊕ T.E //
      label (rowGroup T.graph N.groups) (columnGroup T.graph N.groups) e = g} ≤ 3*T.wires := by
  dsimp only
  let i : Fin D.a := ⟨(D.layout t ht ha).i,(D.layout t ht ha).active⟩
  have eq : (D.layout t ht ha).groups = fun v => D.labels v i := funext (D.groupLabel t ht ha)
  rw [eq]
  exact (child_decreases (TensorGraph.mk T.graph.vertex T.graph.packet) _ _
    D.loadBound D.inventory D.packing (D.positive.trans_le D.sizeBound) i g).1

private theorem Active.smaller (D : Active T) (t ht ha) (g : Fin 64) :
    let N := D.layout t ht ha
    Fintype.card {e : T.E ⊕ T.E //
      label (rowGroup T.graph N.groups) (columnGroup T.graph N.groups) e = g} < T.wires := by
  have := D.child_wire_bound t ht ha g
  have := D.positive.trans_le D.sizeBound
  dsimp only at *
  omega

private noncomputable def Active.polynomial (D : Active T)
    (rec : ∀ U : Input F ell, U.wires<T.wires → Working F ell U.p) (t : ℚ) (ht : t ∈ grid (D.a+1) (2^D.a))
    (ha : 0<taper D.u (height T.wires D.u) t) :
    (Working F ell (nodePrecision T.wires D.a D.u T.p t))[X] :=
  let N := D.layout t ht ha
  let rg := rowGroup T.graph N.groups
  let cg := columnGroup T.graph N.groups
  let n := nodeIndex D.a t
  let p := nodePrecision T.wires D.a D.u T.p t
  let red := reduceUV (reduceScalar p) F ell
  let sample := fun z : Working F ell p =>
    let q := (eval₂RingHom red z).comp (mapRingHom (scalarUV F ell))
    networkSampleWith rg cg D.packet (fun e => (D.slot e).val) N.i
      (groupedVertex T.graph N.groups) (fun g v y => red (groupedEntry T.graph N.groups g v y))
      (fun g H => rec (childInput (T.depth+1) p H) (D.smaller t ht ha g))
      ((range (2^(D.a+1))).image (signedNode (2^D.a))) (D.a+1) p N.weight
      (signedNode (2^D.a) n) (q X) (q (C (oddInverse (D.a+1) (2^D.a))))
  NewtonArrays.interpolate sample N.points

private theorem Active.polynomial_correct (D : Active T)
    (rec : ∀ U : Input F ell, U.wires<T.wires → Working F ell U.p)
    (ih : ∀ U h, rec U h = U.direct) (t ht ha) :
    D.polynomial rec t ht ha = (D.layout t ht ha).polynomial := by
  let N := D.layout t ht ha
  let p := nodePrecision T.wires D.a D.u T.p t
  let rg := rowGroup T.graph N.groups
  let cg := columnGroup T.graph N.groups
  let Child := fun g : Fin 64 => ChildNetwork {e // label rg cg e = g}
    {v // N.groups v = g} D.P (Working F ell p)
  have cb : (fun g (H : Child g) => rec (childInput (T.depth+1) p H) (D.smaller t ht ha g)) =
      (fun _ H => H.contract) := by
    funext g H
    trans (childInput (T.depth+1) p H).direct
    · exact ih _ _
    · have h := child_direct (T.depth+1) p H
      exact h _
  unfold Active.polynomial
  dsimp only
  rw [cb, NewtonArrays.interpolate_eq]
  rfl

/-- The continuation is called only on graphs with strictly fewer wires. -/
private noncomputable def Active.step (monic : F.Monic) (D : Active T)
    (rec : ∀ U : Input F ell, U.wires<T.wires → Working F ell U.p) : Working F ell T.p :=
  assemble (monic.map (reduceScalar T.p)) ell (fun v b => reduceAnswer T.p
    (combine monic ell T.wires D.a D.u T.p (D.polynomial rec) v b))

private theorem Active.step_correct (monic : F.Monic) (D : Active T)
    (rec : ∀ U : Input F ell, U.wires<T.wires → Working F ell U.p)
    (ih : ∀ U h, rec U h = U.direct) : D.step monic rec = T.direct := by
  classical
  unfold Active.step
  have changeEval : D.polynomial rec = fun t ht ha => (D.layout t ht ha).polynomial := by
    funext t ht ha; exact D.polynomial_correct rec ih t ht ha
  rw [changeEval]
  rw [← assemble_coordinate (monic.map (reduceScalar T.p)) T.direct]
  apply congrArg (assemble (monic.map (reduceScalar T.p)) ell)
  funext v b
  change reduceAnswer T.p (combine monic ell T.wires D.a D.u T.p
    (fun t ht ha => (D.layout t ht ha).polynomial) v b) = _
  unfold Input.direct
  rw [reduce_coordinate]
  apply reduceAnswer_correct
  exact parent_from_children monic T.graph D.a D.u T.p D.positive D.depthBound D.sizeBound
    D.packet D.slot D.injective D.layout v b

/-- Well-founded exact contraction given structural plans for active calls.
A policy selects the direct base case or a particular admissible layout. -/
noncomputable def run (monic : F.Monic) (plan : (T : Input F ell) → Option (Active T))
    (T : Input F ell) : Working F ell T.p :=
  match plan T with
  | none => T.leaf
  | some D => D.step monic (fun U _ => run monic plan U)
termination_by T.wires
decreasing_by assumption

theorem run_correct (monic : F.Monic) (plan : (T : Input F ell) → Option (Active T))
    (T : Input F ell) : run monic plan T = T.direct := by
  induction T using (measure (fun U : Input F ell => U.wires)).wf.induction with
  | h T ih =>
    rw [run]
    split
    · exact T.leaf_eq
    · apply Active.step_correct
      exact ih

end ModeCount.Creation
