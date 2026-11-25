import ModeCount.NodeFromChildren

namespace ModeCount.Creation
open Hermite Packet Polynomial Finset
open scoped Classical Polynomial

variable {E V Q G P : Type*} [Fintype E] [DecidableEq E] [Fintype V] [Fintype Q]
    [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
    {F : twoIntegral[X]} {ell : ℕ}

abbrev Working (F : twoIntegral[X]) (ell p : ℕ) := RingUV (F.map (reduceScalar p)) ell

theorem working_nil (p : ℕ) : (2 : Working F ell p)^p = 0 := by
  have h : reduceScalar p ((2:twoIntegral)^p) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
  have h' := congrArg (scalarUV (F.map (reduceScalar p)) ell) h
  simpa only [map_pow,map_ofNat,map_zero] using h'

/-- Per-active-node input contains only combinatorial layout, sample-grid
and ring hypotheses. There is no parent, child, or jet value in the plan. -/
structure NodeLayout (H : ChildNetwork E V Q (RingUV F ell)) (G : Type*)
    (a n p : ℕ) (pkt : E → P) (sl : E → Fin (2^a)) where
  groups : V ⊕ Q → G
  i : ℕ
  active : i<a
  oddNode : ∃ j : ℤ, signedNode (2^a) n = 2^i*(2*j+1)
  orientation : ∀ r c, pkt r = pkt c → rowGroup H groups r ≠ columnGroup H groups c →
    (sl r).val/2^i%2 = (sl c).val/2^i%2
  weight : ℕ
  weightPositive : 0<weight
  weightBound : weight ≤ a+1-i
  points : List (Working F ell p)
  unitDifferences : points.Pairwise (fun x y => IsUnit (x-y))
  capacity : Fintype.card E*(2^(a+1)-1)<points.length
  nontrivial : Nontrivial (Working F ell p)

noncomputable def NodeLayout.polynomial {H : ChildNetwork E V Q (RingUV F ell)}
    {a n p : ℕ} {pkt : E → P} {sl : E → Fin (2^a)} (layout : NodeLayout H G a n p pkt sl) :=
  PointInterpolation.newton (nodeSample H layout.groups a n layout.i p layout.weight pkt sl
    (reduceUV (reduceScalar p) F ell)) layout.points.reverse

theorem NodeLayout.correct {H : ChildNetwork E V Q (RingUV F ell)}
    {a n p : ℕ} {pkt : E → P} {sl : E → Fin (2^a)} (layout : NodeLayout H G a n p pkt sl) :
    layout.polynomial = (rawPolynomial (F := F) (ell := ell) a n pkt sl (tensorWeight H)).map
      (reduceUV (reduceScalar p) F ell) := by
  letI := layout.nontrivial
  have units : layout.points.reverse.Pairwise (fun x y => IsUnit (x-y)) :=
    List.pairwise_reverse.mpr (layout.unitDifferences.imp (fun h => by
      simpa only [neg_sub] using h.neg))
  exact node_from_children H layout.groups a n layout.i p layout.weight pkt sl _
    layout.active layout.oddNode layout.orientation (working_nil p) layout.weightBound
    layout.points.reverse units (by simpa using layout.capacity)

def height (M u : ℕ) := (3*M+u-1)/u
noncomputable def nodePrecision (M a u p : ℕ) (t : ℚ) := p+allowance a M (height M u) t

noncomputable def combine (monic : F.Monic) (ell M a u p : ℕ)
    (activePoly : ∀ t ∈ grid (a+1) (2^a), 0<taper u (height M u) t →
      (Working F ell (nodePrecision M a u p t))[X]) (v b : ℕ) : ℚ :=
  ∑ t ∈ grid (a+1) (2^a), ∑ j ∈ range (taper u (height M u) t),
    (if ht : t ∈ grid (a+1) (2^a) then
        if ha : 0<taper u (height M u) t then
          (liftScalar _ (coordinate (ell := ell) (monic.map (reduceScalar _))
            ((activePoly t ht ha).coeff j) v b)).val
        else 0
      else 0) * gridWeight a u (height M u) t j

/-- Exact parent coordinate modulo 2^p from the actual children at every
active grid node. Inactive nodes require no layout or computed samples. -/
theorem parent_from_children (monic : F.Monic) (H : ChildNetwork E V Q (RingUV F ell))
    (a u p : ℕ) (hu0 : 0<u) (hu : u≤a) (hM : u≤Fintype.card E) (pkt : E → P)
    (sl : E → Fin (2^a)) (hs : Function.Injective (fun e => (pkt e,sl e)))
    (layout : ∀ t ∈ grid (a+1) (2^a), 0<taper u (height (Fintype.card E) u) t →
      NodeLayout H G a (nodeIndex a t) (nodePrecision (Fintype.card E) a u p t) pkt sl)
    (v b : ℕ) :
    ∃ e ∈ twoIntegral, combine monic ell (Fintype.card E) a u p
        (fun t ht ha => (layout t ht ha).polynomial) v b -
      (coordinate (ell := ell) monic H.contract v b).val = (2:ℚ)^p*e := by
  have direct := network_parent_recovery monic H a u p hu0 hu hM pkt sl hs v b
  dsimp only at direct
  unfold combine
  obtain ⟨e,he,hval⟩ := direct
  refine ⟨e,he,?_⟩
  rw [← hval]
  congr 1
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro j hj
  have ha := Nat.zero_lt_of_lt (mem_range.mp hj)
  rw [dif_pos ht,dif_pos ha]
  dsimp only
  rw [(layout t ht ha).correct]
  rfl

end ModeCount.Creation
