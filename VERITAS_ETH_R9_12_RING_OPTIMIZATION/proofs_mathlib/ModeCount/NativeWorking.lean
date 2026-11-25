import ModeCount.NativeJet
import ModeCount.WorkingGrid

namespace ModeCount.NativeJet
open Polynomial NativeProduct Creation
open scoped Polynomial

/-- Bit j records the coefficient of U^j. The leading coefficient is implicit. -/
def taps (f e : ℕ) : List ℕ := (List.range e).filter f.testBit

def index (f e j : ℕ) := (taps f e)[j]?.getD 0

private theorem index_lt (f e j : ℕ) (hj : j < (taps f e).length) : index f e j < e := by
  have hm := List.getElem_mem (l := taps f e) (n := j) hj
  have hb := List.mem_filter.mp hm
  simpa [index, List.getElem?_eq_getElem hj] using List.mem_range.mp hb.1

noncomputable def integerDef (f e : ℕ) : Polynomial ℤ :=
  X^e + ∑ j ∈ Finset.range (taps f e).length, X^(index f e j)

noncomputable def transport (p f e ell : ℕ) :
    RingUV (defining p e (taps f e).length (index f e)) ell →+*
      Working (integralPolynomial (integerDef f e)) ell p := by
  have heq : (integerDef f e).map (Int.castRingHom (ZMod (2^p))) =
      defining p e (taps f e).length (index f e) := by
    simp [integerDef, defining, Polynomial.map_sum]
  rw [← heq]
  exact gridTransport (integerDef f e) ell p

/-- Instantiate both loops with the native tap vector and interpret the returned
coordinates in the working ring used by the recursive contraction theorem. -/
theorem working_product (p f e ell : ℕ) (he : 0<e) (a b : Array2) :
    let cnt := (taps f e).length
    let slot := index f e
    let decode := fun v => transport p f e ell (readJet p e cnt ell slot v)
    decode (product p e cnt ell slot a b) = decode a * decode b := by
  dsimp only
  rw [jet_product _ _ _ _ _ he (index_lt f e), map_mul]

end ModeCount.NativeJet
