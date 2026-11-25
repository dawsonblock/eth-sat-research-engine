import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic

namespace ModeCount.Creation
open Polynomial AdjoinRoot
open scoped Polynomial

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Reduction of both U and V coefficients using a scalar ring map.
The defining polynomial travels with the coefficient precision. -/
noncomputable def extensionMap (f : A →+* B) (F : A[X]) :=
  AdjoinRoot.map f F (F.map f) dvd_rfl

private theorem map_class (f : A →+* B) (F : A[X]) (G : B[X]) (h : G ∣ F.map f) (q : A[X]) :
    AdjoinRoot.map f F G h (mk F q) = mk G (q.map f) := by
  rw [AdjoinRoot.map, lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

/-- The reduced monic representative is obtained by applying the scalar map
coefficientwise, even if the target has zero divisors. -/
theorem map_rep (f : A →+* B) {F : A[X]} (h : F.Monic) (x : AdjoinRoot F) :
    modByMonicHom (h.map f) (extensionMap f F x) = (modByMonicHom h x).map f := by
  obtain ⟨q,rfl⟩ := mk_surjective x
  rw [extensionMap,map_class, modByMonicHom_mk, modByMonicHom_mk, map_modByMonic f h]

abbrev RingUV (F : A[X]) (ell : ℕ) := AdjoinRoot (X^ell : (AdjoinRoot F)[X])

noncomputable def reduceUV (f : A →+* B) (F : A[X]) (ell : ℕ) :
    RingUV F ell →+* RingUV (F.map f) ell :=
  AdjoinRoot.map (extensionMap f F) _ _ (by simp)

noncomputable def coordinate {F : A[X]} (h : F.Monic) {ell : ℕ} (x : RingUV F ell)
    (v u : ℕ) : A :=
  (modByMonicHom h ((modByMonicHom ((monic_X (R := AdjoinRoot F)).pow ell) x).coeff v)).coeff u

/-- Every stored coordinate reduces independently after arithmetic in the
two-variable quotient. This includes all V lengths. -/
theorem reduce_coordinate (f : A →+* B) {F : A[X]} (h : F.Monic) (ell : ℕ)
    (x : RingUV F ell) (v u : ℕ) :
    coordinate (h.map f) (reduceUV f F ell x) v u = f (coordinate h x v u) := by
  obtain ⟨q,rfl⟩ := mk_surjective x
  have hm : reduceUV f F ell (mk _ q) =
      mk _ (q.map (extensionMap f F)) := by
    exact map_class _ _ _ _ _
  rw [hm]
  unfold coordinate
  rw [modByMonicHom_mk,modByMonicHom_mk]
  have hp := Polynomial.map_modByMonic (p := q) (extensionMap f F)
    ((monic_X (R := AdjoinRoot F)).pow ell)
  simp only [Polynomial.map_pow, Polynomial.map_X] at hp
  rw [← hp,coeff_map,map_rep,coeff_map]

/-- Freezing one creation-time coordinate as its canonical integer gives the
same numerical representative at every higher precision. -/
theorem frozen_coordinate (p q : ℕ) (hpq : p ≤ q) (x : ZMod (2^p)) :
    ((x.val : ZMod (2^q))).val = x.val := by
  have h := x.val_lt
  exact ZMod.val_natCast_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide : 0<2) hpq))

private noncomputable def fromArray {e : ℕ} (a : Fin e → A) : A[X] :=
  ∑ i, monomial i.val (a i)

private theorem array_degree {e : ℕ} (a : Fin e → A) : (fromArray a).degree < (e:ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro m hm
  simp only [fromArray,finsetSum_coeff,coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

private theorem array_coeff {e : ℕ} (a : Fin e → A) (j : Fin e) :
    (fromArray a).coeff j.val = a j := by
  simp only [fromArray,finsetSum_coeff,coeff_monomial,Fin.val_inj]
  simp

/-- Freeze the two axes of a creation-time table as integer coordinates. -/
noncomputable def freeze (F : ℤ[X]) (ell p : ℕ) (a : Fin ell → Fin F.natDegree → ZMod (2^p)) :
    RingUV F ell :=
  mk _ (fromArray fun v => mk F (fromArray fun u => ((a v u).val : ℤ)))

theorem freeze_coordinate {F : ℤ[X]} (h : F.Monic) (deg : 0 < F.degree) (ell p q : ℕ) (hpq : p ≤ q)
    (a : Fin ell → Fin F.natDegree → ZMod (2^p)) (v : Fin ell) (u : Fin F.natDegree) :
    let red := Int.castRingHom (ZMod (2^q))
    (coordinate (h.map red) (reduceUV red F ell (freeze F ell p a)) v.val u.val).val =
      (a v u).val := by
  letI := (AdjoinRoot.of.injective_of_monic_of_degree_pos h deg).nontrivial
  dsimp only
  rw [reduce_coordinate _ h]
  unfold coordinate freeze
  rw [modByMonicHom_mk,(modByMonic_eq_self_iff ((monic_X (R := AdjoinRoot F)).pow ell)).mpr
    (by rw [degree_X_pow (R := AdjoinRoot F)]; apply array_degree),array_coeff,modByMonicHom_mk,
    (modByMonic_eq_self_iff h).mpr (by rw [degree_eq_natDegree h.ne_zero]; apply array_degree),array_coeff]
  simpa using frozen_coordinate p q hpq (a v u)

end ModeCount.Creation
