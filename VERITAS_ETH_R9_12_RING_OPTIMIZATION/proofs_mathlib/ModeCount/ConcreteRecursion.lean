import ModeCount.ProducedBuckets
import ModeCount.PrescribedSchedule

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet PacketAddress WholeWord
open scoped Classical Polynomial

/-- Only the wire and vertex enumerations are supplied. Finite input identifiers
determine these in the executable. All label, packet and slot choices are derived. -/
structure Numbering {F ell} (T : Input F ell) where
  edge : Fin T.wires ≃ T.E
  vertex : Fin (Fintype.card (T.V ⊕ T.Q)) ≃ T.V ⊕ T.Q

noncomputable def Numbering.ofFinite {F ell} (T : Input F ell) : Numbering T :=
  ⟨(Fintype.equivFin T.E).symm,(Fintype.equivFin (T.V ⊕ T.Q)).symm⟩

private theorem reindex_card {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (P : B → Prop) [DecidablePred P] :
    (univ.filter (fun x => P (e x))).card=(univ.filter P).card := by
  classical
  simpa only [Fintype.card_subtype] using
    (Fintype.card_congr (e.subtypeEquiv (p:=fun x => P (e x)) (q:=P) (by intro x; rfl)))

noncomputable def compilePacked {ell e : ℕ} {f : ℤ[X]} (mf : f.Monic) (pos : 0<f.natDegree)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree=e) (hell : 0<ell)
    {T : Input (integralPolynomial f) ell} (numbering : Numbering T) (strong : Bool) (D : Request T e) : Active T := by
  classical
  let a := D.a
  let edges := fun n => (T.graph.vertex (numbering.edge n),T.graph.packet (numbering.edge n))
  let vs := (List.finRange _).map numbering.vertex
  have nd : vs.Nodup := (List.nodup_finRange _).map numbering.vertex.injective
  have all (v) : v∈vs := List.mem_map.mpr ⟨numbering.vertex.symm v,by simp,by simp⟩
  let s := vs.foldl (assign edges (words 64 a)) (fun _ => none)
  let labels := read s
  let H := PacketOrdinal.classHeight edges vs a
  let ks := PacketOrdinal.keys 64 a H
  let base : Fin a := ⟨0,D.positive.trans_le D.level⟩
  let d := PacketOrdinal.packed edges vs base
  let num := numbering.edge.symm
  let pkt := fun x => d.packet (num x)
  let sl := fun x => (⟨PacketOrdinal.returnedSlot edges vs a (num x),by
    rw [PacketOrdinal.returnedSlot_eq edges vs base]; exact PacketOrdinal.packed_within edges vs base _⟩ : Fin (2^a))
  have readSlot (x) : (sl x).val=d.slot (num x) := PacketOrdinal.returnedSlot_eq edges vs base _
  have rows v : (univ.filter fun n => (edges n).1=v).card≤D.degreeLimit :=
    (reindex_card numbering.edge (fun x => T.graph.vertex x=v)).le.trans (D.rows v)
  have cols v : (univ.filter fun n => (edges n).2=v).card≤D.degreeLimit :=
    (reindex_card numbering.edge (fun x => T.graph.packet x=v)).le.trans (D.columns v)
  have facts := returned_children (a:=a) edges vs nd all rows cols
    (by simpa [a] using D.large) (by simpa [a] using D.padded) (D.positive.trans_le D.size)
  have inv : ks.length*2^a=H*(64^a)^2 := by rw [PacketOrdinal.key_count]; exact facts.2.1
  have cap : ks.length*2^a≤3*T.wires := by rw [PacketOrdinal.key_count]; exact facts.2.2.1
  have inject : Function.Injective (fun x => (pkt x,sl x)) := by
    intro x y eq
    apply num.injective
    apply PacketOrdinal.packed_injective edges vs base
    have keyEq := congrArg Prod.fst eq
    have slEq := congrArg Prod.snd eq
    exact Prod.ext keyEq ((readSlot x).symm.trans ((congrArg Fin.val slEq).trans (readSlot y)))
  let index := fun t => val2 (signedNode (2^a) (nodeIndex a t))
  let cnt := T.wires*(2^(a+1)-1)+1
  let localPlan (t : ℚ) (ht : t∈grid (a+1) (2^a)) (ha : 0<taper D.u (height T.wires D.u) t) :
      NodeLayout T.graph (Fin 64) a (nodeIndex a t) (nodePrecision T.wires a D.u T.p t) pkt sl := by
    have hi := active_coordinate a D.u _ t ht ha D.level
    let ix : Fin a := ⟨index t,hi.1⟩
    let point := PacketOrdinal.packed edges vs ix
    let p := nodePrecision T.wires a D.u T.p t
    refine {
      groups := fun v => labels v ix
      i := index t
      active := hi.1
      oddNode := hi.2
      orientation := ?_
      weight := if strong then a+1-index t else 1
      weightPositive := by have hx : index t<a := hi.1; cases strong <;> simp <;> omega
      weightBound := by have hx : index t<a := hi.1; cases strong <;> simp <;> omega
      points := workingGrid f e ell p cnt
      unitDifferences := workingGrid_units f e ell p cnt D.capacity irr degree
      capacity := by rw [workingGrid_length]; exact Nat.lt_succ_self _
      nontrivial := working_nontrivial f mf pos ell p hell (by dsimp [p,nodePrecision]; have := D.precision; omega) }
    intro r c same cross
    change (sl r).val/2^(index t)%2 = (sl c).val/2^(index t)%2
    rw [readSlot,readSlot]
    apply point.crossing_orientation (num r) (num c) same
    rw [(PacketOrdinal.packed_labels edges vs ix _).1,(PacketOrdinal.packed_labels edges vs ix _).2]
    simpa [PacketOrdinal.produced,edges,num,s,labels,rowGroup,columnGroup] using cross
  refine {
    a := a
    u := D.u
    positive := D.positive
    depthBound := D.level
    sizeBound := D.size
    P := Fin ks.length
    packet := pkt
    slot := sl
    injective := inject
    labels := labels
    Hpad := H
    loadBound := ?_
    inventory := by simpa using inv
    packing := by simpa using cap
    layout := localPlan
    groupLabel := by intros; rfl }
  intro γ
  unfold load
  rw [←reindex_card numbering.edge]
  exact facts.1 γ

/-- At every recursive level, build the complete labeled multigraph and packet
addresses from the enumerations. Contraction, decrease and recovery are theorems. -/
theorem packed_recursive_contraction {ell lam : ℕ} {f : ℤ[X]} (s : ℕ)
    (mf : f.Monic) (positive : 0<f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree=4*lam) (hell : 0<ell)
    (order : (T : Input (integralPolynomial f) ell) → Numbering T) (strong : Bool)
    (T : Input (integralPolynomial f) ell) :
    run (mf.map _) (fun U => (sourceRequest s lam U).map
      (compilePacked mf positive irr degree hell (order U) strong)) T =
      reduceUV (reduceScalar T.p) (integralPolynomial f) ell T.graph.contract :=
  run_correct _ _ T

end ModeCount.Creation
