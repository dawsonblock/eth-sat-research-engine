-- Generated from choose_polynomial and is_irreducible by scripts/extract_field_search.py
import ModeCount.BinaryPolynomial

namespace ModeCount.FieldSourceExpr
open BinaryPolynomial

def candidate (degree low : ℕ) := ((1 <<< degree) ||| low)
def square (y f : ℕ) := (mulMod y y f)
def due (d k : ℕ) : Bool := decide (((d % k) = 0) ∧ (k < d) ∧ ((d / k) > 1))
def reject (y x f : ℕ) : Bool := decide ((gcdSteps f.size (y ^^^ x) f) ≠ 1)

end ModeCount.FieldSourceExpr
