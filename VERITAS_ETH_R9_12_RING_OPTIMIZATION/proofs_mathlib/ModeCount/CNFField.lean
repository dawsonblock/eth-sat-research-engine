import ModeCount.InterpolationUnits
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Nat.Size

namespace ModeCount.CNFField
open Creation Polynomial
open scoped Polynomial
noncomputable section

/-- The solver can use any monic integral lift with this residue-field
degree. The existence proof works at every positive size. -/
structure Data (s : ℕ) where
  poly : ℤ[X]
  monic : poly.Monic
  positive : 0<poly.natDegree
  irreducible : Irreducible (poly.map modTwo)
  degree : (poly.map modTwo).degree=↑(4*(s-1).size : ℕ)

theorem available (s : ℕ) (hs : 2≤s) : Nonempty (Data s) := by
  let d := 4*(s-1).size
  have hd : 0<d := Nat.mul_pos (by decide) (Nat.size_pos.mpr (by omega))
  let L := GaloisField 2 d
  obtain ⟨a,primitive⟩ := Field.exists_primitive_element_of_finite_bot (ZMod 2) L
  let q := minpoly (ZMod 2) a
  have integral := IsIntegral.of_finite (ZMod 2) a
  have hm : q.Monic := minpoly.monic integral
  have deg : q.natDegree=d := ((Field.primitive_element_iff_minpoly_natDegree_eq _ a).mp primitive).trans
    (GaloisField.finrank 2 hd.ne')
  obtain ⟨f,red,sz,monic⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (f:=modTwo) ZMod.intCast_surjective q) hm
  refine ⟨⟨f,monic,by simpa [sz,deg] using hd,?_,?_⟩⟩
  · rw [red]; exact minpoly.irreducible integral
  · rw [red,degree_eq_natDegree hm.ne_zero,deg]

end
end ModeCount.CNFField
