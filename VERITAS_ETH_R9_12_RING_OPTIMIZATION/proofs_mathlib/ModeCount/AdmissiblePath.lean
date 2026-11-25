import ModeCount.PrescribedSchedule
import ModeCount.ChildDegree

namespace ModeCount.Creation
open Hermite Polynomial RawLayout Packet Finset
open scoped Classical Polynomial

/-- Degree counts port occurrences, including every parallel wire. -/
def degreeOK {F : twoIntegral[X]} {ell : ℕ} (T : Input F ell) (delta : ℕ) : Prop :=
  (∀ r,Fintype.card {e // T.graph.vertex e=r} ≤ delta) ∧
  (∀ c,Fintype.card {e // T.graph.packet e=c} ≤ delta)

/-- Restrict Reachable to the endpoints used by constructChild. Tensor
entries are unrestricted: the bounds apply to every point and every tuple. -/
inductive SourcePath {F : twoIntegral[X]} {ell : ℕ} (C s lam : ℕ) : Input F ell → Prop
  | root (T : Input F ell) (depth : T.depth=0) (size : T.wires≤C*s)
      (pos : 0<T.p) (precision : T.p≤C*s) (deg : degreeOK T (degreeLimit s)) : SourcePath C s lam T
  | child {T : Input F ell} (before : SourcePath C s lam T) (active : leafLimit s lam<T.wires)
      (D : Active T) (atA : D.a=aSched lam T.depth) (atU : D.u=uSched lam T.depth)
      (t ht ha) (g : Fin 64)
      (H : ChildNetwork {e // label (rowGroup T.graph (D.layout t ht ha).groups)
          (columnGroup T.graph (D.layout t ht ha).groups) e=g}
        {v // (D.layout t ht ha).groups v=g} D.P
        (Working F ell (nodePrecision T.wires D.a D.u T.p t)))
      (inherit : H.vertex=groupedVertex T.graph (D.layout t ht ha).groups g)
      (packet : H.packet=fun e => halfPacket D.packet e.val) :
      SourcePath C s lam (childInput (T.depth+1) _ H)

theorem SourcePath.reachable {F : twoIntegral[X]} {ell C s lam : ℕ} {T : Input F ell}
    (path : SourcePath C s lam T) : Reachable C s lam T := by
  induction path with
  | root T hd hm hp hP _ => exact .root T hd hm hp hP
  | child _ _ D ra ru t ht ha g H _ _ ih => exact .child ih D ra ru t ht ha g H

theorem path_degree (C : ℕ) :
    ∃ limit, ∀ lam ≥ limit, ∀ {F : twoIntegral[X]} {ell s : ℕ} {T : Input F ell},
    2^(lam-1) ≤ s → s ≤ 2^lam → SourcePath C s lam T → degreeOK T (degreeLimit s) := by
  obtain ⟨limit,pack⟩ := eventually_packing_schedule C
  refine ⟨max 1 limit,?_⟩
  intro lam hl F ell s T lo hi path
  induction path with
  | root _ _ _ _ _ deg => exact deg
  | @child T before active D ra ru t ht ha g H inherit packet ih =>
    have hm := (reachable_bounds before.reachable).1
    have hsize := (Nat.le_mul_of_pos_right T.wires (by positivity : 0<8^T.depth)).trans hm
    have har := (Nat.div_lt_iff_lt_mul (Nat.sqrt_pos.mpr (show 0<lam by omega))).mp active
    have hs : s ≤ T.wires*lam.sqrt := by omega
    have packBound := (pack lam (by omega) T.depth s T.wires lo hi hs hsize).2.2.1
    have align {X : Type} (A B : Fintype X) : @Fintype.card X A = @Fintype.card X B := by
      rw [Subsingleton.elim A B]
    constructor
    · intro r
      change Fintype.card {e // H.vertex e=r} ≤ _
      rw [inherit]
      exact (align _ _).le.trans (grouped_degree _ g r _ ih.1 ih.2)
    · intro k
      change Fintype.card {e // H.packet e=k} ≤ _
      rw [packet]
      exact (packet_degree D _ _ g k).trans (ra ▸ packBound)

/-- Above the leaf threshold a reachable child always has a source request.
All quantitative and graph conditions follow from the root and the actual
child endpoints. -/
theorem path_activates (C : ℕ) :
    ∃ limit, ∀ lam ≥ limit, ∀ {f : ℤ[X]} {ell s : ℕ} {T : Input (integralPolynomial f) ell},
    2^(lam-1) ≤ s → s ≤ 2^lam → SourcePath C s lam T → leafLimit s lam<T.wires →
    ∃ D, sourceRequest s lam T=some D ∧ D.a=aSched lam T.depth ∧
      D.u=uSched lam T.depth ∧ D.degreeLimit=degreeLimit s := by
  obtain ⟨p,deg⟩ := path_degree C
  obtain ⟨q,adm⟩ := source_activates C
  refine ⟨max p q,?_⟩
  intro lam hl f ell s T lo hi path active
  obtain ⟨rows,cols⟩ := deg lam (by omega) lo hi path
  apply adm lam (by omega) lo hi path.reachable active
  · simpa only [Fintype.card_subtype] using rows
  · simpa only [Fintype.card_subtype] using cols

end ModeCount.Creation
