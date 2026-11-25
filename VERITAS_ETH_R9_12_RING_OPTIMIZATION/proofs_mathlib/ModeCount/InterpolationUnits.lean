import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import ModeCount.CreationCoordinates
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NormNum

namespace ModeCount.Creation
open Polynomial AdjoinRoot
open scoped Polynomial

abbrev modTwo := Int.castRingHom (ZMod 2)

noncomputable def integerClass (F : ℤ[X]) (p : ℕ) :=
  (mk (F.map (Int.castRingHom (ZMod (2^p))))).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod (2^p))))

private theorem even_polynomial {q : ℤ[X]} (hz : q.map modTwo = 0) : C (2:ℤ) ∣ q := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro n
  have h := congrArg (fun f : (ZMod 2)[X] => f.coeff n) hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa [modTwo] using h)

/-- Nonzero, reduced residue polynomials give units in the exact coefficient
extension at every precision. The proof lifts a Bezout identity and uses
nilpotence of two. -/
theorem class_unit (F d : ℤ[X]) (p : ℕ) (irr : Irreducible (F.map modTwo))
    (hn : d.map modTwo ≠ 0) (hd : (d.map modTwo).degree < (F.map modTwo).degree) :
    IsUnit (integerClass F p d) := by
  obtain cop | dvd := irr.isCoprime_or_dvd (d.map modTwo)
  swap
  · exact False.elim (hd.not_ge (degree_le_of_dvd dvd hn))
  obtain ⟨a,b,hab⟩ := cop
  have sur : Function.Surjective (Polynomial.map modTwo) :=
    Polynomial.map_surjective _ ZMod.intCast_surjective
  obtain ⟨A,rfl⟩ := sur a
  obtain ⟨B,rfl⟩ := sur b
  obtain ⟨q,hq⟩ := even_polynomial (q := A*F+B*d-1) (by simp [hab])
  let φ := integerClass F p
  have hF : φ F = 0 := AdjoinRoot.mk_self
  have hh := congrArg φ hq
  have htwo : φ (C 2) = 2 := by rw [Polynomial.C_ofNat,map_ofNat]
  change φ (A*F+B*d-1) = φ (C 2*q) at hh
  simp only [map_sub,map_add,map_mul,map_one,hF,mul_zero,zero_add,htwo] at hh
  let red := Int.castRingHom (ZMod (2^p))
  have nil : (2 : AdjoinRoot (F.map red))^p = 0 := by
    have h : (2:ZMod (2^p))^p = 0 := by
      rw [show (2:ZMod (2^p))^p = ((2^p:ℕ):ZMod (2^p)) by push_cast; rfl,ZMod.natCast_self]
    have h' := congrArg (of (F.map red)) h
    simpa only [map_pow,map_ofNat,map_zero] using h'
  have hn' : IsNilpotent (2*φ q) := ⟨p,by rw [mul_pow,nil,zero_mul]⟩
  have hu := hn'.isUnit_one_add
  rw [show 1 + 2*φ q = φ B*φ d by linear_combination -hh] at hu
  exact isUnit_of_mul_isUnit_right hu

noncomputable def binaryNode {e : ℕ} (word : Fin e → Bool) : ℤ[X] :=
  ∑ j, monomial j.val (if word j then 1 else 0)

private theorem binary_coeff {e : ℕ} (word : Fin e → Bool) (j : Fin e) :
    ((binaryNode word).map modTwo).coeff j = if word j then 1 else 0 := by
  simp [binaryNode,coeff_map,finsetSum_coeff,coeff_monomial,Fin.val_inj,apply_ite modTwo]

private theorem binary_degree {e : ℕ} (word : Fin e → Bool) :
    ((binaryNode word).map modTwo).degree < (e:ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro m hm
  have h (j : Fin e) : j.val ≠ m := by omega
  simp [binaryNode,coeff_map,finsetSum_coeff,coeff_monomial,h]

theorem binary_differences {e : ℕ} (F : ℤ[X]) (p : ℕ)
    (irr : Irreducible (F.map modTwo)) (hd : (F.map modTwo).degree = e)
    {x y : Fin e → Bool} (hne : x ≠ y) :
    IsUnit (integerClass F p (binaryNode x) - integerClass F p (binaryNode y)) := by
  rw [← map_sub]
  apply class_unit F _ p irr
  · intro h
    apply hne
    funext j
    have hj := congrArg (fun q : (ZMod 2)[X] => q.coeff j) h
    simp only [Polynomial.map_sub,coeff_sub,binary_coeff,coeff_zero] at hj
    cases hx : x j <;> cases hy : y j <;> simp_all
  · rw [Polynomial.map_sub,hd]
    exact (degree_sub_le ..).trans_lt (max_lt (binary_degree x) (binary_degree y))

/-- Binary-coordinate lifts in the order used by interpolate_values. -/
noncomputable def sampleGrid (F : ℤ[X]) (e ell p count : ℕ) :
    List (RingUV (F.map (Int.castRingHom (ZMod (2^p)))) ell) :=
  List.ofFn fun n : Fin count => of (X^ell)
    (integerClass F p (binaryNode fun j : Fin e => n.val.testBit j.val))

theorem sample_grid_units (F : ℤ[X]) (e ell p count : ℕ) (bound : count ≤ 2^e)
    (irr : Irreducible (F.map modTwo)) (degree : (F.map modTwo).degree = e) :
    (sampleGrid F e ell p count).Pairwise (fun x y => IsUnit (x-y)) := by
  apply List.pairwise_ofFn.mpr
  intro n m hnm
  rw [← map_sub]
  apply IsUnit.map _ (binary_differences F p irr degree ?_)
  intro eq
  apply (ne_of_lt hnm)
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<e
  · exact congrFun eq ⟨j,hj⟩
  · have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_eq_false_of_lt (n.isLt.trans_le (bound.trans h)),
      Nat.testBit_eq_false_of_lt (m.isLt.trans_le (bound.trans h))]

end ModeCount.Creation
