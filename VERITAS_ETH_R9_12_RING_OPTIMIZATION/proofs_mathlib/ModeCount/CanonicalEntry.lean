import ModeCount.ChildLift

namespace ModeCount.Creation
open Polynomial AdjoinRoot Hermite
open scoped Polynomial

/-- Integer representatives are applied coefficientwise. No additivity of
the representative operation is used. -/
noncomputable def liftPoly {A B : Type*} [CommRing A] [CommRing B]
    (lift : B → A) (f : B[X]) : A[X] :=
  f.sum fun j b => monomial j (lift b)

private theorem map_liftPoly {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (lift : B → A) (sectionLaw : Function.RightInverse lift q) (f : B[X]) :
    (liftPoly lift f).map q = f := by
  unfold liftPoly Polynomial.sum
  simp only [Polynomial.map_sum, map_monomial, sectionLaw _]
  exact sum_monomial_eq f

/-- Canonical coordinates of the newly created packet are frozen first in U,
then in V. The parent keeps the original tensor callbacks for inherited vertices. -/
noncomputable def packetLift {F : twoIntegral[X]} (monic : F.Monic) (ell p : ℕ)
    (x : RingUV (F.map (reduceScalar p)) ell) : RingUV F ell :=
  let scalar := fun b : AdjoinRoot (F.map (reduceScalar p)) =>
    mk F (liftPoly (liftScalar p) (modByMonicHom (monic.map _) b))
  mk _ (liftPoly scalar (modByMonicHom ((monic_X (R := AdjoinRoot (F.map (reduceScalar p)))).pow ell) x))

theorem packetLift_section {F : twoIntegral[X]} (monic : F.Monic) (ell p : ℕ) :
    Function.RightInverse (packetLift monic ell p) (reduceUV (reduceScalar p) F ell) := by
  intro x
  let q := reduceScalar p
  let scalar := fun b : AdjoinRoot (F.map q) =>
    mk F (liftPoly (liftScalar p) (modByMonicHom (monic.map q) b))
  have hs : Function.RightInverse scalar (extensionMap q F) := by
    intro b
    change extensionMap q F (mk F _) = b
    rw [extensionMap, AdjoinRoot.map, lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
        ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, map_liftPoly q (liftScalar p) (canonicalWord_spec p)]
    exact mk_leftInverse _ _
  unfold packetLift reduceUV
  rw [AdjoinRoot.map, lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
      ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, map_liftPoly _ scalar hs]
  exact mk_leftInverse _ _

private theorem liftPoly_coeff {A B : Type*} [CommRing A] [CommRing B]
    (lift : B → A) (hz : lift 0 = 0) (f : B[X]) (n : ℕ) :
    (liftPoly lift f).coeff n = lift (f.coeff n) := by
  classical
  simp only [liftPoly, Polynomial.sum, finsetSum_coeff, coeff_monomial]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single_of_mem n hn (fun j _ h => if_neg h)]
    simp
  · rw [Finset.sum_eq_zero (fun j hj => if_neg (by rintro rfl; exact hn hj)),
      Polynomial.notMem_support_iff.mp hn, hz]

private theorem lift_representative {A B : Type*} [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B]
    {F : A[X]} {G : B[X]} (hf : F.Monic) (hg : G.Monic) (hd : G.degree ≤ F.degree)
    (lift : B → A) (hz : lift 0 = 0) (x : AdjoinRoot G) :
    modByMonicHom hf (mk F (liftPoly lift (modByMonicHom hg x))) =
      liftPoly lift (modByMonicHom hg x) := by
  obtain ⟨f,rfl⟩ := mk_surjective x
  rw [modByMonicHom_mk, modByMonicHom_mk]
  apply (modByMonic_eq_self_iff hf).mpr
  refine lt_of_le_of_lt ((degree_le_iff_coeff_zero _ _).mpr ?_)
    ((degree_modByMonic_lt f hg).trans_le hd)
  intro n hn
  rw [liftPoly_coeff lift hz, coeff_eq_zero_of_degree_lt hn, hz]

/-- The lifted packet stores the actual canonical integer of each basis
coordinate, including all implicit zero coefficients outside its support. -/
theorem packetLift_coordinate {F : twoIntegral[X]} (hf : F.Monic) (ell p : ℕ)
    [Nontrivial (Residue p)] [Nontrivial (AdjoinRoot (F.map (reduceScalar p)))]
    [Nontrivial (AdjoinRoot F)] (x : RingUV (F.map (reduceScalar p)) ell) (v u : ℕ) :
    coordinate hf (packetLift hf ell p x) v u =
      liftScalar p (coordinate (hf.map (reduceScalar p)) x v u) := by
  let q := reduceScalar p
  have hz : liftScalar p 0 = 0 := by
    have h := canonicalWord_read p (0 : ZMod (2^p))
    simpa [liftScalar] using congrArg (fun w : ZMod (2^p) => (w.val : twoIntegral)) h
  let sc := fun b : AdjoinRoot (F.map q) =>
    mk F (liftPoly (liftScalar p) (modByMonicHom (hf.map q) b))
  have sz : sc 0 = 0 := by simp [sc, liftPoly]
  unfold coordinate packetLift
  rw [lift_representative _ _ (by simp) sc sz, liftPoly_coeff sc sz]
  dsimp only [sc]
  rw [lift_representative hf _ degree_map_le _ hz, liftPoly_coeff _ hz]

/-- Reevaluating a frozen packet at any higher precision returns the exact
same stored word. This is stronger than agreement modulo its creation precision. -/
theorem packetLift_higher {F : twoIntegral[X]} (hf : F.Monic) (ell p q : ℕ) (hpq : p ≤ q)
    [Nontrivial (Residue p)] [Nontrivial (AdjoinRoot (F.map (reduceScalar p)))]
    [Nontrivial (AdjoinRoot F)] (x : RingUV (F.map (reduceScalar p)) ell) (v u : ℕ) :
    (canonicalWord q (coordinate (hf.map (reduceScalar q))
      (reduceUV (reduceScalar q) F ell (packetLift hf ell p x)) v u)).val =
      (canonicalWord p (coordinate (hf.map (reduceScalar p)) x v u)).val := by
  rw [reduce_coordinate _ hf, packetLift_coordinate]
  let w := canonicalWord p (coordinate (hf.map (reduceScalar p)) x v u)
  let high : ZMod (2^q) := w.val
  have same : high.val = w.val := frozen_coordinate p q hpq w
  change (canonicalWord q (reduceScalar q (w.val : twoIntegral))).val = w.val
  rw [← same, canonicalWord_read]

end ModeCount.Creation
