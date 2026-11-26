import ModeCount.CreationCoordinates
import ModeCount.ParentRecovery
import Mathlib.RingTheory.Ideal.Quotient.Defs

namespace ModeCount.Creation
open Polynomial Hermite Finset
open scoped Polynomial

def precisionIdeal (p : ℕ) : Ideal twoIntegral := Ideal.span {(2 : twoIntegral)^p}

abbrev Residue (p : ℕ) := twoIntegral ⧸ precisionIdeal p
def reduceScalar (p : ℕ) := Ideal.Quotient.mk (precisionIdeal p)

/-- Python's integer representative represents the same precision-ideal
class as an odd-denominator rational whenever their cross products agree in
ZMod. All divisions in the error witness are divisions by an odd integer. -/
theorem zmod_represents (p : ℕ) (x num den : ℤ) (hd : Odd den) (b : twoIntegral)
    (value : (b:ℚ) = (num:ℚ)/den)
    (residue : (x : ZMod (2^p)) * (den : ZMod (2^p)) = (num : ZMod (2^p))) :
    reduceScalar p (x : twoIntegral) = reduceScalar p b := by
  have hd0 : den ≠ 0 := by intro h; simpa [h] using hd
  have hden : (den:ℚ) ≠ 0 := by exact_mod_cast hd0
  have hval : padicValInt 2 den = 0 := padicValInt.eq_zero_iff.mpr
    (Or.inr (Or.inr (by obtain ⟨k,hk⟩ := hd; intro ⟨j,hj⟩; omega)))
  have hcross : ((x*den-num : ℤ) : ZMod (2^p)) = 0 := by
    simpa only [Int.cast_sub,Int.cast_mul,sub_eq_zero] using residue
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcross
  have he : (k:ℚ)/den ∈ twoIntegral := by
    change 0 ≤ padicValRat 2 _
    by_cases h : k=0
    · simp [h]
    · rw [padicValRat.div (by exact_mod_cast h) hden,padicValRat.of_int,padicValRat.of_int,hval]
      simp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨⟨_,he⟩,Subtype.ext ?_⟩
  change (x:ℚ)-b = (2:ℚ)^p*((k:ℚ)/den)
  rw [value]
  have h : (x:ℚ)*den-num = (2:ℚ)^p*k := by exact_mod_cast hk
  field_simp
  linear_combination h

/-- A two-integral rational has an odd reduced denominator. -/
theorem odd_denominator (b : twoIntegral) : Odd b.val.den := by
  have hb : 0 ≤ (padicValInt 2 b.val.num : ℤ) - padicValNat 2 b.val.den := b.property
  have hd : padicValNat 2 b.val.den = 0 := by
    rcases Rat.num_or_den_zero_padicVal b.val Nat.prime_two with h | h <;> omega
  have := padicValNat.eq_zero_iff.mp hd
  exact Nat.odd_iff.mpr (by have := b.val.den_pos; omega)

private theorem integer_word_exists (p : ℕ) (x : Residue p) :
    ∃ w : ZMod (2^p), reduceScalar p (w.val : twoIntegral) = x := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  have odd := odd_denominator b
  let den : ZMod (2^p) := b.val.den
  have unit : IsUnit den := (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.coprime_two_right.mpr odd).pow_right p)
  let w : ZMod (2^p) := b.val.num * den⁻¹
  refine ⟨w, ?_⟩
  apply zmod_represents p (w.val : ℤ) b.val.num (b.val.den : ℤ) (by exact_mod_cast odd) b
  · simpa using b.val.num_div_den.symm
  · push_cast
    rw [ZMod.natCast_zmod_val]
    exact (mul_assoc _ _ _).trans (by rw [ZMod.inv_mul_of_unit _ unit, mul_one])

/-- The word is unique, including precision zero. Two congruent integers
differ by a multiple of 2^p after clearing an odd denominator. -/
theorem word_injective (p : ℕ) :
    Function.Injective (fun w : ZMod (2^p) => reduceScalar p (w.val : twoIntegral)) := by
  intro x y h
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h : _ ∈ precisionIdeal p)
  have diff := congrArg (fun z : twoIntegral => z.val) hb
  change (x.val:ℚ)-y.val = (2:ℚ)^p*b.val at diff
  have cross : ((x.val:ℤ)-y.val)*b.val.den = (2:ℤ)^p*b.val.num := by
    exact_mod_cast (show ((x.val:ℚ)-y.val)*b.val.den = (2:ℚ)^p*b.val.num by
      rw [diff,mul_assoc, Rat.mul_den_eq_num])
  have unit : IsUnit (b.val.den : ZMod (2^p)) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.coprime_two_right.mpr (odd_denominator b)).pow_right p)
  have hzero := congrArg (Int.castRingHom (ZMod (2^p))) cross
  have modulus : (2:ZMod (2^p))^p = 0 := by exact_mod_cast ZMod.natCast_self (2^p)
  simp only [map_mul,map_sub,map_pow,map_ofNat,map_natCast,Int.coe_castRingHom,
    ZMod.natCast_zmod_val,modulus,zero_mul] at hzero
  exact sub_eq_zero.mp (unit.mul_left_inj.mp (hzero.trans (zero_mul _).symm))

noncomputable def canonicalWord (p : ℕ) (b : Residue p) : ZMod (2^p) :=
  (integer_word_exists p b).choose

theorem canonicalWord_spec (p : ℕ) (b : Residue p) :
    reduceScalar p ((canonicalWord p b).val : twoIntegral) = b :=
  (integer_word_exists p b).choose_spec

theorem canonicalWord_read (p : ℕ) (w : ZMod (2^p)) :
    canonicalWord p (reduceScalar p (w.val : twoIntegral)) = w :=
  word_injective p (canonicalWord_spec p _)

noncomputable def liftScalar (p : ℕ) (b : Residue p) : twoIntegral :=
  (canonicalWord p b).val

theorem residue_error (p : ℕ) (b : twoIntegral) :
    ∃ e ∈ twoIntegral, ((liftScalar p (reduceScalar p b) : twoIntegral) : ℚ)-b = (2:ℚ)^p*e := by
  have h : reduceScalar p (liftScalar p (reduceScalar p b)) = reduceScalar p b :=
    canonicalWord_spec p _
  obtain ⟨e,he⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h : _ ∈ precisionIdeal p)
  refine ⟨(e:ℚ),e.property,?_⟩
  exact congrArg (fun x : twoIntegral => (x:ℚ)) he

/-- A coefficient of the fully reduced local U,V point polynomial meets
exactly the scalar error contract consumed by tapered recovery. -/
theorem local_jet_error (p : ℕ) {F : twoIntegral[X]} (h : F.Monic)
    (ell : ℕ) (poly : (RingUV F ell)[X]) (j v u : ℕ) :
    let red := reduceScalar p
    let result := poly.map (reduceUV red F ell)
    ∃ e ∈ twoIntegral,
      ((liftScalar p (coordinate (h.map red) (result.coeff j) v u) : twoIntegral) : ℚ) -
        coordinate h (poly.coeff j) v u = (2:ℚ)^p*e := by
  dsimp only
  rw [coeff_map,reduce_coordinate _ h]
  exact residue_error p _

/-- Extract a scalar coordinate *after* multiplying all lifted vertex
entries. A U,V product can mix its input coordinates. Keeping the two
Boolean assignments in the joint weight permits all such couplings. -/
noncomputable def jointDeformation {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]
    (a : ℕ) (packet : E → P) (slot : E → Fin (2^a))
    (weight : (E → Bool) → (E → Bool) → ℚ) : ℚ[X] :=
  ∑ y, deformation a packet slot (fun z => if z=y then 1 else 0) (weight y)

theorem joint_origin {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]
    (a : ℕ) (packet : E → P) (slot : E → Fin (2^a))
    (hs : Function.Injective (fun e => (packet e,slot e)))
    (weight : (E → Bool) → (E → Bool) → ℚ) :
    (jointDeformation a packet slot weight).eval 0 = ∑ x, weight x x := by
  classical
  simp only [jointDeformation,eval_finsetSum,deformation_origin a packet slot hs,ite_mul,one_mul,zero_mul]
  simp

/-- Coordinate recovery at the origin using the actual quotient at each
Hermite node. The remaining input is a lift-level identification with the
Hasse coefficients of the parent's deformation at that node. -/
theorem parent_from_reduced_polynomials {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]
    (a u p : ℕ) (hu0 : 0<u) (hu : u≤a) (hM : u≤Fintype.card E)
    (packet : E → P) (slot : E → Fin (2^a)) (hs : Function.Injective (fun e => (packet e,slot e)))
    (weight : (E → Bool) → (E → Bool) → ℚ) {F : twoIntegral[X]} (monic : F.Monic) (ell v b : ℕ)
    (poly : ℚ → (RingUV F ell)[X]) :
    let M := Fintype.card E
    let h := (3*M+u-1)/u
    let prec := fun t => p+allowance a M h t
    let D := jointDeformation a packet slot weight
    let jet := fun t j => ((liftScalar (prec t)
      (coordinate (monic.map (reduceScalar (prec t)))
        (((poly t).map (reduceUV (reduceScalar (prec t)) F ell)).coeff j) v b) : twoIntegral) : ℚ)
    (∀ t ∈ grid (a+1) (2^a), ∀ j < taper u h t,
      (coordinate (ell := ell) monic ((poly t).coeff j) v b).val = (D.comp (C ((2:ℚ)^(a+1))*X+C t)).coeff j) →
    ∃ e ∈ twoIntegral, (∑ t ∈ grid (a+1) (2^a), ∑ j ∈ range (taper u h t),
      jet t j * gridWeight a u h t j) - (∑ x, weight x x) = (2:ℚ)^p*e := by
  dsimp only
  intro liftEquality
  rw [← joint_origin a packet slot hs weight]
  apply tapered_recovery a u _ p hu0 hu hM
  · unfold jointDeformation
    apply natDegree_sum_le_of_forall_le
    intro y _
    exact deformation_degree ..
  intro t ht j hj
  dsimp only
  rw [← liftEquality t ht j hj]
  exact local_jet_error _ monic ell (poly t) j v b

end ModeCount.Creation
