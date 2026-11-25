import ModeCount.NativeProduct
import ModeCount.PointInterpolation

namespace ModeCount.NewtonArrays
open Polynomial NativeProduct
open scoped Polynomial
variable {R : Type*} [CommRing R]

/-- A prefix denotes the coefficients in increasing order, as in interpolate_values. -/
noncomputable def poly (n : ℕ) (v : ℕ → R) := value C (X : R[X]) n v

def horner (x : R) : ℕ → (ℕ → R) → R
  | 0,_ => 0
  | n+1,v => horner x n (fun j => v (j+1)) * x + v 0

theorem horner_eq (x : R) (n : ℕ) (v : ℕ → R) : horner x n v = (poly n v).eval x := by
  induction n generalizing v with
  | zero => simp [horner, poly, value]
  | succ n ih =>
    rw [horner, ih]
    simp only [poly, value, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_mul, Finset.sum_range_succ']
    simp [pow_succ, mul_assoc]

/-- Both writes to next_basis for row j, in order. -/
def basisStep (x : R) (b : ℕ → R) (j : ℕ) (v : ℕ → R) :=
  addAt (addAt v j (-(x*b j))) (j+1) (b j)

theorem basis_eq (x : R) (b : ℕ → R) (n : ℕ) :
    poly (n+1) (loop (basisStep x b) (fun _ => 0) n) = (X-C x)*poly n b := by
  have prefix_eq (m : ℕ) (hm : m ≤ n) :
      poly (n+1) (loop (basisStep x b) (fun _ => 0) m) = (X-C x)*poly m b := by
    induction m with
    | zero => simp [poly, value, loop]
    | succ m ih =>
      rw [loop]
      unfold basisStep poly
      rw [value_addAt C X _ (by omega), value_addAt C X _ (by omega)]
      change poly (n+1) (loop (basisStep x b) (fun _ => 0) m) + _ + _ = _
      rw [ih (by omega)]
      simp only [poly, value, map_neg, map_mul, Finset.sum_range_succ, pow_succ]
      ring
  exact prefix_eq n le_rfl

structure State (R : Type*) where
  size : ℕ
  coefficients : ℕ → R
  basis : ℕ → R

def initial : State R := ⟨0, fun _ => 0, fun _ => 1⟩

noncomputable def step (sample : R → R) (x : R) (s : State R) : State R :=
  let n := s.size
  let c := (sample x - horner x n s.coefficients) * Ring.inverse (horner x (n+1) s.basis)
  ⟨n+1, fun j => (if j < n then s.coefficients j else 0) + c * s.basis j,
   loop (basisStep x s.basis) (fun _ => 0) (n+1)⟩

private theorem extend (n : ℕ) (v b : ℕ → R) (c : R) :
    poly (n+1) (fun j => (if j < n then v j else 0) + c * b j) =
      poly n v + C c * poly (n+1) b := by
  classical
  simp only [poly, value, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc]
  congr 1
  rw [Finset.sum_range_succ]
  simp only [lt_irrefl, ite_false, map_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

/-- The most recently processed point is at the head, matching newton's order. -/
noncomputable def run (sample : R → R) : List R → State R
  | [] => initial
  | x::xs => step sample x (run sample xs)

theorem arrays_refine (sample : R → R) (xs : List R) :
    let s := run sample xs
    poly s.size s.coefficients = PointInterpolation.newton sample xs ∧
    poly (s.size+1) s.basis = PointInterpolation.basis xs := by
  induction xs with
  | nil => simp [run, initial, poly, value, PointInterpolation.newton, PointInterpolation.basis]
  | cons x xs ih =>
    obtain ⟨hc,hb⟩ := ih
    simp only [run, step, extend, basis_eq, horner_eq, hc, hb, PointInterpolation.newton,
      PointInterpolation.basis, and_self]

noncomputable def interpolate (sample : R → R) (xs : List R) : R[X] :=
  let s := run sample xs.reverse
  poly s.size s.coefficients

theorem interpolate_eq (sample : R → R) (xs : List R) :
    interpolate sample xs = PointInterpolation.newton sample xs.reverse := (arrays_refine sample xs.reverse).1

end ModeCount.NewtonArrays
