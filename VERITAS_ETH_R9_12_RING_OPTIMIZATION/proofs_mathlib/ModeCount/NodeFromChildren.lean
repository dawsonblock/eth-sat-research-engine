import ModeCount.NetworkSample
import ModeCount.FrozenGraph
import ModeCount.RawPointEvaluation

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet RawLayout
open scoped Classical Polynomial

private theorem signedGrid (a : ℕ) :
    (range (2^(a+1))).image (signedNode (2^a)) = Ico (-(2:ℤ)^a) (2^a) := by
  ext z
  simp only [mem_image,mem_range,mem_Ico,signedNode,pow_succ]
  constructor
  · rintro ⟨m,hm,rfl⟩
    have h : (m:ℤ)<(2:ℤ)^a*2 := by exact_mod_cast hm
    push_cast; omega
  · rintro ⟨lo,hi⟩
    refine ⟨(z+(2:ℤ)^a).toNat,?_,?_⟩
    · have h : (z+(2:ℤ)^a).toNat < ((2:ℤ)^a*2).toNat := by omega
      exact_mod_cast h
    · push_cast; omega

variable {E V Q G P A : Type*} [Fintype E] [DecidableEq E] [Fintype V] [Fintype Q]
    [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P] [CommRing A]
    {F : twoIntegral[X]} {ell : ℕ}
    (H : ChildNetwork E V Q (RingUV F ell)) (groups : V ⊕ Q → G)
    (a n i p w : ℕ) (pkt : E → P) (sl : E → Fin (2^a)) (red : RingUV F ell →+* A)

noncomputable def nodeSample (z : A) : A :=
  let rg := rowGroup H groups
  let cg := columnGroup H groups
  let q := (eval₂RingHom red z).comp (mapRingHom (scalarUV F ell))
  networkSample rg cg pkt (fun e => (sl e).val) i (groupedVertex H groups)
    (fun g v y => red (groupedEntry H groups g v y))
    ((range (2^(a+1))).image (signedNode (2^a))) (a+1) p w (signedNode (2^a) n)
    (q X) (q (C (oddInverse (a+1) (2^a))))

/-- The reduced raw-network polynomial is recovered by evaluating the explicit
sum of constructed child contractions. No compatibility of polynomials,
samples, or derivatives is assumed. -/
theorem node_from_children [Nontrivial A]
    (hi : i<a) (odd : ∃ j : ℤ, signedNode (2^a) n = 2^i*(2*j+1))
    (orientation : ∀ r c, pkt r = pkt c → rowGroup H groups r ≠ columnGroup H groups c →
      (sl r).val/2^i%2 = (sl c).val/2^i%2)
    (hp : (2:A)^p = 0) (hw : w≤a+1-i) (xs : List A)
    (units : xs.Pairwise (fun x y => IsUnit (x-y)))
    (capacity : Fintype.card E*(2^(a+1)-1) < xs.length) :
    PointInterpolation.newton (nodeSample H groups a n i p w pkt sl red) xs =
      (rawPolynomial (F := F) (ell := ell) a n pkt sl (tensorWeight H)).map red := by
  classical
  apply PointInterpolation.newton_exact _ _ _ units
  · intro z _
    rw [← eval₂_eq_eval_map]
    change _ = (eval₂RingHom red z) _
    let rg := rowGroup H groups
    let cg := columnGroup H groups
    let old := oldProduct (label rg cg) (groupedVertex H groups) (groupedEntry H groups)
    have wt : tensorWeight H = fun y x => ∏ g, old g (groupBits (label rg cg) (Sum.elim y x) g) := by
      funext y x; exact (grouped_weight H groups y x).symm
    rw [wt,raw_eval_point red z a n rg cg pkt sl old]
    unfold nodeSample
    have mapOld (g : G) (y : Bits (label rg cg) g) : red (old g y) =
        oldProduct (label rg cg) (groupedVertex H groups)
          (fun g v y => red (groupedEntry H groups g v y)) g y := map_prod red _ _
    simp_rw [mapOld]
    symm
    let q := (eval₂RingHom red z).comp (mapRingHom (scalarUV F ell))
    apply network_sample_exact rg cg pkt (fun e => (sl e).val) i (groupedVertex H groups)
      (fun g v y => red (groupedEntry H groups g v y)) _ (a+1) p w (signedNode (2^a) n)
      (q X) (q (C (oddInverse (a+1) (2^a)))) hp (by omega) hw
    obtain ⟨j,hj⟩ := odd
    rw [hj,signedGrid]
    exact geometry rg cg pkt (fun e => (sl e).val) i hi (fun e => (sl e).isLt) orientation j
  · apply degree_le_natDegree.trans_lt
    have hdeg : ((rawPolynomial (F := F) (ell := ell) a n pkt sl (tensorWeight H)).map red).natDegree < xs.length :=
      natDegree_map_le.trans_lt ((raw_degree a n pkt sl (tensorWeight H)).trans_lt capacity)
    exact_mod_cast hdeg

end ModeCount.Creation
