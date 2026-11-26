import ModeCount.SourceCNF
import ModeCount.ConcreteRecursion

namespace ModeCount.SourceCNF
open Creation Hermite Polynomial
open scoped Classical Polynomial

variable {E R C : Type} [Fintype E] [Fintype R] [Fintype C]

/-- Encode Boolean clause and equality entries as integral constants with ell=1. -/
noncomputable def rootInput (G : Layout E R C) (f : ℤ[X]) (p : ℕ) :
    Input (integralPolynomial f) 1 where
  E := E
  V := R
  Q := C
  graph := castNetwork G _
  p := p

private theorem cast_count_product (W : Type*) [CommSemiring W] (a u : ℕ) :
    (a : W) * 2^u = ((a * 2^u : ℕ) : W) := by simp

/-- Under the prescribed packing and field setup, execution of the all-depth
recursive contraction on the SAT network, followed by restoring the unused
variables, yields the model count in the working ring. -/
theorem packed_count (G : Layout E R C) {A U : Type*} [Fintype A] [Fintype U]
    (name : Component G ≃ A) {f : ℤ[X]} {lam : ℕ} (s : ℕ) (mf : f.Monic)
    (positive : 0 < f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree = 4 * lam)
    (order : (T : Input (integralPolynomial f) 1) → Numbering T) (strong : Bool) :
    let T := rootInput G f (Fintype.card A + Fintype.card U + 1)
    run (mf.map _) (fun Z => (sourceRequest s lam Z).map
      (compilePacked mf positive irr degree (by decide) (order Z) strong)) T *
      2^(Fintype.card U) =
      (Nat.card {x : A ⊕ U → Bool // clausesHold G (fun e => x (.inl (name (componentOf G e))))} :
        Working (integralPolynomial f) 1 T.p) := by
  dsimp only
  rw [packed_recursive_contraction s mf positive irr degree (by decide) order strong]
  rw [all_declared_models G name]
  dsimp only [rootInput]
  let S := RingUV (integralPolynomial f) 1
  let red := reduceUV (reduceScalar (Fintype.card A + Fintype.card U + 1)) (integralPolynomial f) 1
  have castEq := @cast_contract E R C G S _ _ (fun x y : E => Classical.propDecidable (x=y)) _ _
  calc
    _ = red ((network G).contract : S) * 2^(Fintype.card U) :=
      congrArg (fun x : S => red x * 2^(Fintype.card U)) castEq
    _ = _ := by
      rw [map_natCast]
      exact cast_count_product _ _ _

end ModeCount.SourceCNF
