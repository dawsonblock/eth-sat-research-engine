import ModeCount.SparseQueryValue
import Mathlib.Data.List.DropRight

namespace ModeCount.SparseDivision
open Polynomial SparseQueryValue
open scoped Polynomial

noncomputable def polynomial : List ℤ → ℤ[X]
  | [] => 0
  | c::cs => C c + X*polynomial cs

/-- High to low, with the propagated coefficient retained for the next position. -/
def scan : List ℤ → ℤ × List ℤ
  | [] => (0,[])
  | c::cs =>
    let tail := scan cs
    let top := c+tail.1
    (top,top::tail.2)

def divide (xs : List ℤ) : List ℤ × (ℤ × ℤ) :=
  let tail := scan (xs.drop 2)
  (tail.2.rdropWhile (· == 0),(xs[0]?.getD 0,xs[1]?.getD 0+tail.1))

private theorem scan_value (cs : List ℤ) :
    X*polynomial cs = C (scan cs).1 + (X-1)*polynomial (scan cs).2 := by
  induction cs with
  | nil => simp [polynomial,scan]
  | cons c cs ih =>
    simp only [scan,polynomial,map_add]
    linear_combination X*ih

private theorem pad_zero (cs : List ℤ) : polynomial (cs++[0])=polynomial cs := by
  induction cs with
  | nil => simp [polynomial]
  | cons _ _ ih => simp [polynomial,ih]

private theorem trim (cs : List ℤ) : polynomial (cs.rdropWhile (· == 0))=polynomial cs := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton t x ih =>
    rw [List.rdropWhile_concat]
    by_cases hz : x=0
    · subst x; simp [ih,pad_zero]
    · simp [hz]

private theorem divide_value (xs : List ℤ) :
    C (divide xs).2.1 + X*C (divide xs).2.2 + h*polynomial (divide xs).1 = polynomial xs := by
  cases xs with
  | nil => simp [divide,scan,polynomial]
  | cons a xs =>
    cases xs with
    | nil => simp [divide,scan,polynomial]
    | cons b cs =>
      simp only [divide,List.drop_succ_cons,List.drop_zero,List.getElem?_cons_zero,
        List.getElem?_cons_succ,Option.getD_some,trim,map_add,polynomial,h]
      linear_combination -X * (scan_value cs)

theorem division_correct (xs : List ℤ) :
    polynomial xs /ₘ h = polynomial (divide xs).1 ∧
    polynomial xs %ₘ h = C (divide xs).2.1 + X*C (divide xs).2.2 := by
  have low : (X:ℤ[X]).degree < (2:ℕ) := by simp
  have mon : h.Monic := monic_X_pow_sub low
  have deg : h.degree=2 := by
    unfold h; rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low),degree_X_pow]; rfl
  apply div_modByMonic_unique _ _ mon
  refine ⟨divide_value xs,?_⟩
  rw [deg]
  apply (degree_lt_iff_coeff_zero _ 2).mpr
  intro j hj
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2+b=(b+1)+1 by omega,coeff_add,coeff_X_mul,coeff_C,coeff_C]
  simp


def expansion : ℕ → List ℤ → List (ℤ × ℤ)
  | 0,_ => []
  | n+1,xs =>
    let step := divide xs
    step.2 :: expansion n step.1

def evaluate {R : Type*} [CommRing R] (y z : R) : List (ℤ × ℤ) → R
  | [] => 0
  | (a,b)::rest => (a:R)+y*(b:R)+z*evaluate y z rest

/-- The integer coefficient loop supplies exactly the affine digits used by
the common-zero theorem for any ring in which the caller evaluates them. -/
theorem expansion_correct {R : Type*} [CommRing R] (y z : R) (n : ℕ) (xs : List ℤ) :
    evaluate y z (expansion n xs)=digits y z n (polynomial xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [expansion,evaluate,digits,(division_correct xs).1,(division_correct xs).2,
      eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom,ih]

end ModeCount.SparseDivision
