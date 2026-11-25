import ModeCount.ParentFromChildren
import ModeCount.InterpolationUnits

namespace ModeCount.Creation
open Polynomial Hermite AdjoinRoot
open scoped Polynomial

noncomputable abbrev integralPolynomial (f : ℤ[X]) := f.map (Int.castRingHom twoIntegral)

private theorem scalar_nil (p : ℕ) : (2:Residue p)^p=0 := by
  have h : reduceScalar p ((2:twoIntegral)^p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  simpa only [map_pow,map_ofNat] using h

private noncomputable def fromZMod (p : ℕ) : ZMod (2^p) →+* Residue p :=
  ZMod.castHom (m := ringChar (Residue p)) ((ringChar.spec (Residue p) _).mp
    (by simpa using scalar_nil p)) (Residue p)

private theorem mapPoly (f : ℤ[X]) (p : ℕ) :
    (f.map (Int.castRingHom (ZMod (2^p)))).map (fromZMod p) =
      (integralPolynomial f).map (reduceScalar p) := by
  unfold integralPolynomial
  simp only [map_map]
  congr 1
  exact RingHom.ext_int _ _

noncomputable def gridTransport (f : ℤ[X]) (ell p : ℕ) :
    RingUV (f.map (Int.castRingHom (ZMod (2^p)))) ell →+* Working (integralPolynomial f) ell p :=
  by
    unfold Working
    rw [← mapPoly f p]
    exact reduceUV (fromZMod p) (f.map (Int.castRingHom (ZMod (2^p)))) ell

noncomputable def workingGrid (f : ℤ[X]) (e ell p count : ℕ) :=
  (sampleGrid f e ell p count).map (gridTransport f ell p)

theorem workingGrid_length (f : ℤ[X]) (e ell p count : ℕ) :
    (workingGrid f e ell p count).length=count := by simp [workingGrid,sampleGrid]

theorem workingGrid_units (f : ℤ[X]) (e ell p count : ℕ) (bound : count ≤ 2^e)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree=e) :
    (workingGrid f e ell p count).Pairwise (fun x y => IsUnit (x-y)) := by
  apply List.pairwise_map.mpr
  apply (sample_grid_units f e ell p count bound irr degree).imp
  intro x y h
  exact (map_sub (gridTransport f ell p) x y) ▸ h.map (gridTransport f ell p)

private theorem properResidue (p : ℕ) (hp : 0<p) : Nontrivial (Residue p) := by
  apply nontrivial_of_ne 1 0
  intro eq
  have h : reduceScalar p 1 = 0 := by simpa using eq
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h : (1:twoIntegral) ∈ precisionIdeal p)
  have hh := congrArg (fun x : twoIntegral => x.val) hb
  change (1:ℚ)=2^p*b.val at hh
  have bn : b.val≠0 := by intro hz; simp [hz] at hh
  have hv := congrArg (padicValRat 2) hh
  simp only [padicValRat.one,padicValRat.mul (pow_ne_zero _ (by decide : (2:ℚ)≠0)) bn,
    padicValRat.pow,show padicValRat 2 2=1 from padicValRat.self (by decide),mul_one] at hv
  have hb0 : 0≤padicValRat 2 b.val := b.property
  omega

theorem working_nontrivial (f : ℤ[X]) (monic : f.Monic) (degree : 0<f.natDegree)
    (ell p : ℕ) (hell : 0<ell) (hp : 0<p) : Nontrivial (Working (integralPolynomial f) ell p) := by
  letI := properResidue p hp
  let F := (integralPolynomial f).map (reduceScalar p)
  have hm : F.Monic := (monic.map _).map _
  have hd : F.natDegree=f.natDegree := ((monic.map (Int.castRingHom twoIntegral)).natDegree_map _).trans (monic.natDegree_map _)
  letI : Nontrivial (AdjoinRoot F) := (nontrivial_iff_of_monic hm).mpr (by
    rw [degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast degree)
  apply (nontrivial_iff_of_monic ((monic_X (R := AdjoinRoot F)).pow ell)).mpr
  rw [degree_X_pow]
  exact_mod_cast hell

end ModeCount.Creation
