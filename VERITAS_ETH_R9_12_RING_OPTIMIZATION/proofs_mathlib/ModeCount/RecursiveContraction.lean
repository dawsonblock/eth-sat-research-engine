import ModeCount.WordRecovery
import ModeCount.CanonicalEntry
import ModeCount.ChildDecrease
import ModeCount.NewtonArrays
import ModeCount.LeafLoop

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet RawLayout
open scoped Classical Polynomial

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

/-- Child descriptions hold the inherited tensors and the newly frozen packets
over the integral ring. The call precision only controls their evaluation. -/
def childInput {E V P : Type} [Fintype E] [Fintype V] [Fintype P]
    (depth p : ℕ) (H : ChildNetwork E V P (RingUV F ell)) : Input F ell :=
  {E := E, V := V, Q := P, graph := H, p := p, depth := depth}

private theorem child_direct_map {E V P : Type} [Fintype E] [Fintype V] [Fintype P]
    (depth p : ℕ) (H : ChildNetwork E V P (RingUV F ell))
    (K : ChildNetwork E V P (Working F ell p)) (dec : DecidableEq E)
    (h : mapNetwork H (reduceUV (reduceScalar p) F ell) = K) :
    (childInput depth p H).direct = @ChildNetwork.contract E V P _ _ _ dec _ _ K := by
  subst K
  have eq : dec = (fun x y : E => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  rw [eq]
  exact (@contract_map E V P _ _ _ (fun x y : E => Classical.propDecidable (x=y))
    _ _ _ _ H (reduceUV (reduceScalar p) F ell)).symm

private noncomputable def integralChild (monic : F.Monic) (D : Active T) (t ht ha) (g : Fin 64)
    (recipe : ∀ k, CellBits (rowGroup T.graph (D.layout t ht ha).groups)
      (columnGroup T.graph (D.layout t ht ha).groups) D.packet g k →
      Working F ell (nodePrecision T.wires D.a D.u T.p t)) :=
  let groups := (D.layout t ht ha).groups
  ChildNetwork.mk (groupedVertex T.graph groups g) (fun e => halfPacket D.packet e.val)
    (groupedEntry T.graph groups g)
    (fun k bits => packetLift monic ell _ (recipe k bits))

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

private noncomputable def Active.polynomial (monic : F.Monic) (D : Active T)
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
      (fun g recipe => rec (childInput (T.depth+1) p (integralChild monic D t ht ha g recipe)) (D.smaller t ht ha g))
      ((range (2^(D.a+1))).image (signedNode (2^D.a))) (D.a+1) p N.weight
      (signedNode (2^D.a) n) (q X) (q (C (oddInverse (D.a+1) (2^D.a))))
  NewtonArrays.interpolate sample N.points

private theorem Active.polynomial_correct (monic : F.Monic) (D : Active T)
    (rec : ∀ U : Input F ell, U.wires<T.wires → Working F ell U.p)
    (ih : ∀ U h, rec U h = U.direct) (t ht ha) :
    D.polynomial monic rec t ht ha = (D.layout t ht ha).polynomial := by
  let N := D.layout t ht ha
  let p := nodePrecision T.wires D.a D.u T.p t
  let rg := rowGroup T.graph N.groups
  let cg := columnGroup T.graph N.groups
  let Recipe := fun g : Fin 64 => ∀ k, CellBits rg cg D.packet g k → Working F ell p
  let red := reduceUV (reduceScalar p) F ell
  have cb : (fun g (recipe : Recipe g) =>
      rec (childInput (T.depth+1) p (integralChild monic D t ht ha g recipe)) (D.smaller t ht ha g)) =
      (fun g recipe => (ChildNetwork.mk (groupedVertex T.graph N.groups g)
        (fun e => halfPacket D.packet e.val) (fun v y => red (groupedEntry T.graph N.groups g v y))
        recipe).contract) := by
    funext g recipe
    trans (childInput (T.depth+1) p (integralChild monic D t ht ha g recipe)).direct
    · exact ih _ _
    apply child_direct_map
    have frozen : (fun k bits => red (packetLift monic ell p (recipe k bits))) = recipe := by
      funext k bits
      exact packetLift_section monic ell p _
    exact congrArg (fun f : Recipe g => ChildNetwork.mk (groupedVertex T.graph N.groups g)
      (fun e => halfPacket D.packet e.val) (fun v y => red (groupedEntry T.graph N.groups g v y)) f) frozen
  unfold Active.polynomial
  dsimp only
  rw [cb, NewtonArrays.interpolate_eq]
  rfl

/-- The continuation is called only on graphs with strictly fewer wires. -/
private noncomputable def Active.step (monic : F.Monic) (D : Active T)
    (rec : ∀ U : Input F ell, U.wires<T.wires → Working F ell U.p) : Working F ell T.p :=
  assemble (monic.map (reduceScalar T.p)) ell (fun v b =>
    let terms := recoveryTerms monic ell T.wires D.a D.u T.p (D.polynomial monic rec) v b
    reduceScalar T.p (readWord terms (recoveryGuard T.wires D.a D.u) T.p : twoIntegral))

private theorem Active.step_correct (monic : F.Monic) (D : Active T)
    (rec : ∀ U : Input F ell, U.wires<T.wires → Working F ell U.p)
    (ih : ∀ U h, rec U h = U.direct) : D.step monic rec = T.direct := by
  classical
  unfold Active.step
  have changeEval : D.polynomial monic rec = fun t ht ha => (D.layout t ht ha).polynomial := by
    funext t ht ha; exact D.polynomial_correct monic rec ih t ht ha
  rw [changeEval]
  rw [← assemble_coordinate (monic.map (reduceScalar T.p)) T.direct]
  apply congrArg (assemble (monic.map (reduceScalar T.p)) ell)
  funext v b
  let polys := fun t ht ha => (D.layout t ht ha).polynomial
  let terms := recoveryTerms monic ell T.wires D.a D.u T.p polys v b
  let parent := coordinate (ell := ell) monic T.graph.contract v b
  change reduceScalar T.p (readWord terms (recoveryGuard T.wires D.a D.u) T.p : twoIntegral) = _
  unfold Input.direct
  rw [reduce_coordinate]
  have err := parent_from_children monic T.graph D.a D.u T.p D.positive D.depthBound D.sizeBound
    D.packet D.slot D.injective D.layout v b
  change ∃ e ∈ twoIntegral, combine monic ell T.wires D.a D.u T.p polys v b - parent.val = (2:ℚ)^T.p*e at err
  rw [← recoveryTerms_sum monic ell T.wires D.a D.u T.p polys v b] at err
  rw [(readWord_correct terms _ T.p (recoveryGuard_valid monic ell _ _ _ T.p D.depthBound D.sizeBound polys v b) parent err).2, canonicalWord_spec]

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
