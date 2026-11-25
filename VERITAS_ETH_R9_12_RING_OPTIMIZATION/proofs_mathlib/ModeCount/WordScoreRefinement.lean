import ModeCount.WholeWordPacking
import ModeCount.PythonWordScore
namespace ModeCount.WholeWord
open Finset NaturalKernel WordPackingSource
variable {K R C : Type*} [Fintype K] [DecidableEq K] [DecidableEq R] [DecidableEq C]

/-- The first write and all additions to total in the checked Python pair loop.
The two inputs to each contribution come from the side-specific agreement model. -/
def sourceScore {m : ℕ} (edges : Fin m → Edge R C) (f : R → Option K) (g : C → Option K) :=
  diagonal.eval ![m,Fintype.card K] + ∑ i, ∑ j : Fin m, if j < i then
    contribution.eval ![agreement f (edges i).1 (edges j).1, agreement g (edges i).2 (edges j).2]
    else 0

theorem source_score_exact {m : ℕ} (edges : Fin m → Edge R C) (f : R → Option K) (g : C → Option K) :
    sourceScore edges f g=score edges f g := by
  rw [triangular_score]
  unfold sourceScore
  have diag (x y : ℕ) : diagonal.eval ![x,y]=x*y^2 := by rw [pow_two]; rfl
  have term (x y : ℕ) : contribution.eval ![x,y]=2*(x*y) := by
    change 2*x*y = _; ring
  simp only [diag,term,pair]

end ModeCount.WholeWord
