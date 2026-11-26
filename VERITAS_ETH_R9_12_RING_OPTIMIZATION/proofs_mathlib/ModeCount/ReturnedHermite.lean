import ModeCount.ReturnedRecovery

namespace ModeCount.ReturnedHermite
open Creation ReturnedNetwork ReturnedRecovery RawLayout PacketOrdinal Hermite Polynomial Finset
open scoped Polynomial Classical

noncomputable section
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {m a u p ell : ℕ}
    (N : Parent R C m) {f : ℤ[X]} (mf : f.Monic)
    (plan : (U : Input (integralPolynomial f) ell) → Option (Active U))
    (tensor : R ⊕ C → List Bool → RingUV (integralPolynomial f) ell)
    (depth ext : ℕ) (strong : Bool) (hu : u≤a)
local notation "F" => integralPolynomial f
local notation "hf" => mf.map (Int.castRingHom twoIntegral)

private def activeIndex (t : ℚ) (ht : t∈grid (a+1) (2^a)) (ha : 0<taper u (height m u) t) : Fin a :=
  ⟨val2 (signedNode (2^a) (nodeIndex a t)),(active_coordinate a u _ t ht ha hu).1⟩

private def oddIndex (t : ℚ) := (signedNode (2^a) (nodeIndex a t)/((2:ℤ)^val2 (signedNode (2^a) (nodeIndex a t))))/2

private theorem node_value (t : ℚ) (ht : t∈grid (a+1) (2^a)) (ha : 0<taper u (height m u) t) :
    signedNode (2^a) (nodeIndex a t) = (2:ℤ)^(activeIndex hu t ht ha).val*(2*oddIndex (a:=a) t+1) := by
  obtain ⟨j,h⟩ := (active_coordinate a u _ t ht ha hu).2
  let z := signedNode (2^a) (nodeIndex a t)
  let d := (2:ℤ)^(val2 z)
  have pos : 0<d := by dsimp [d]; positivity
  have fact : z=d*(2*j+1) := h
  have div : z/d=2*j+1 := by conv_lhs => rw [fact,Int.mul_ediv_cancel_left _ (ne_of_gt pos)]
  change z = d*(2*((z/d)/2)+1)
  rw [div,show (2*j+1)/2=j by omega]
  exact fact

private def firstWeight (strong : Bool) (a i : ℕ) := if strong then a+1-i else 1

def node (t : ℚ) (ht : t∈grid (a+1) (2^a)) (ha : 0<taper u (height m u) t) :
    (Working F ell (Creation.nodePrecision m a u p t))[X] :=
  let ix := activeIndex hu t ht ha
  let prec := Creation.nodePrecision m a u p t
  let w := firstWeight strong a ix.val
  have hw : 0<w := by dsimp [w,firstWeight]; split <;> have := ix.isLt <;> omega
  NewtonArrays.interpolate (ReturnedRecovery.point N ix hf plan tensor depth (oddIndex (a:=a) t) prec w hw)
    (workingGrid f ext ell prec (m*(2^(a+1)-1)+1))

local notation "polys" => node (p:=p) N mf plan tensor depth ext strong hu

variable (base : Fin a) (pos : 0<f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree=ext) (hell : 0<ell) (hp : 0<p)
    (capacity : m*(2^(a+1)-1)+1 ≤ 2^ext)
local notation "packetID" => DirectedLayout.Layout.packet (packed N.ends N.labelOrder base)

include pos irr degree hell hp capacity in
theorem node_eq (t : ℚ) (ht : t∈grid (a+1) (2^a)) (ha : 0<taper u (height m u) t) :
    polys t ht ha = (rawPolynomial a (nodeIndex a t) packetID (slot N base) (ReturnedRecovery.weight N tensor)).map
      (reduceUV (reduceScalar (Creation.nodePrecision m a u p t)) F ell) := by
  let := working_nontrivial f mf pos ell (Creation.nodePrecision m a u p t) hell (by unfold Creation.nodePrecision; omega)
  unfold node
  dsimp only
  apply ReturnedRecovery.node_polynomial
  · exact node_value hu t ht ha
  · dsimp only [firstWeight]; split <;> have := (activeIndex hu t ht ha).isLt <;> omega
  · exact workingGrid_units _ _ _ _ _ capacity irr degree
  · rw [workingGrid_length]; omega

/-- One complete active parent, including the integer Hermite word guard and
reassembly of every coefficient. Children use the well-founded contraction run. -/
def recover : Working F ell p :=
  assemble ((hf).map (reduceScalar p)) ell (fun v b =>
    let terms := recoveryTerms hf ell m a u p polys v b
    reduceScalar p (readWord terms (recoveryGuard m a u) p : twoIntegral))

include pos irr degree hell hp capacity in
theorem recovered_parent (hu0 : 0<u) (size : u ≤ m) :
    recover (p:=p) N mf plan tensor depth ext strong hu =
    reduceUV (reduceScalar p) F ell (∑ x, ReturnedRecovery.weight N tensor x x) := by
  let base' : Fin a := ⟨0,hu0.trans_le hu⟩
  let pkt := (packed N.ends N.labelOrder base').packet
  let sl := slot N base'
  have inject : Function.Injective (fun e => (pkt e,sl e)) := by
    intro x y h
    have keyEq := congrArg Prod.fst h
    apply packed_injective N.ends N.labelOrder base'
    exact Prod.ext keyEq (((returnedSlot_eq N.ends N.labelOrder base' x).symm.trans
      (congrArg (fun pair => (Prod.snd pair : Fin (2^a)).val) h)).trans (returnedSlot_eq N.ends N.labelOrder base' y))
  let parent := ∑ x, ReturnedRecovery.weight N tensor x x
  change _ = reduceUV (reduceScalar p) F ell parent
  unfold recover
  rw [←assemble_coordinate ((hf).map (reduceScalar p)) (reduceUV (reduceScalar p) F ell parent)]
  apply congrArg (assemble ((hf).map (reduceScalar p)) ell)
  funext v b
  rw [reduce_coordinate]
  let terms := recoveryTerms hf ell m a u p polys v b
  let target := coordinate hf parent v b
  have raw := raw_parent_recovery hf (ell:=ell) a u p hu0 hu (by simpa using size : u≤Fintype.card (Fin m))
    pkt sl inject (ReturnedRecovery.weight N tensor) v b
  have err : ∃ e∈twoIntegral, combine hf ell m a u p polys v b -target.val=(2:ℚ)^p*e := by
    obtain ⟨e,mem,eq⟩ := raw
    refine ⟨e,mem,?_⟩
    simp only [Fintype.card_fin] at eq
    rw [←eq]
    unfold combine
    apply congrArg₂ (·-·)
    · apply sum_congr rfl
      intro t ht
      apply sum_congr rfl
      intro j hj
      have ha := Nat.zero_lt_of_lt (mem_range.mp hj)
      rw [dite_eq_left ht,dite_eq_left ha,node_eq N mf plan tensor depth ext strong hu base' pos irr degree hell hp capacity t ht ha]
      let c := fun prec : ℕ => (liftScalar prec (coordinate ((hf).map (reduceScalar prec))
        (((rawPolynomial a (nodeIndex a t) pkt sl (ReturnedRecovery.weight N tensor)).map
          (reduceUV (reduceScalar prec) F ell)).coeff j) v b)).val
      change c (Creation.nodePrecision m a u p t)*_ = c (Creation.nodePrecision (Fintype.card (Fin m)) a u p t)*_
      rw [Fintype.card_fin]
      rfl
    · have sumCoord : coordinate hf parent v b = ∑ x, coordinate hf (ReturnedRecovery.weight N tensor x x) v b := by
        simp only [parent,coordinate,map_sum,finsetSum_coeff]
      dsimp only [target]
      rw [sumCoord]
      exact map_sum twoIntegral.subtype _ _
  rw [←recoveryTerms_sum hf ell m a u p polys v b] at err
  change reduceScalar p (readWord terms _ p : twoIntegral) = reduceScalar p target
  rw [(readWord_correct terms _ p (recoveryGuard_valid hf ell _ _ _ p hu size polys v b) target err).2,canonicalWord_spec]

end
end ModeCount.ReturnedHermite
