import ModeCount.SparseDegreeAdmission
import ModeCount.SparseHeavyLoads
import ModeCount.SparseLeafScale
import ModeCount.SparseQueryShape

namespace ModeCount.SparseReachableAdmission
open Finset SourceCNF SparseTraversal SparseQueryValue GreedyHashes SparseGreedyCount
open TannerReduction SparseHeavyLoads SparseDegreeAdmission
open scoped Classical
noncomputable section

def system (S : ClauseSet) (n : ℕ) (base : List (Row S.card)) {P : ℕ}
    (indices : List (Index S.card P)) (j : Fin (rowList indices ++ base).length) : Finset (Finset (Fin n)) :=
  equation (SparseQueryShape.terms S n) ((rowList indices ++ base).get j)

def admits {I : Type} [Fintype I] [LinearOrder I] {n : ℕ}
    (ms : I → Finset (Finset (Fin n))) : Prop :=
  ∀ (h : Finset (H ms)) (K : ℕ), preflight (branchRows ms h) n K≤degreeLimit (groupSize n)

private theorem row_transfer {V : Type} (p q : DecidableEq V) (ms : Finset (Finset V)) :
    (@scope V p ms).card ≤ (@scope V q ms).card := by
  cases Subsingleton.elim p q
  exact le_rfl

private theorem col_transfer {I V : Type} (a b : Fintype I) (p q : DecidableEq V)
    (ms : I → Finset (Finset V)) (v : V)
    (dp : DecidablePred (fun i => v∈@scope V p (ms i))) (dq : DecidablePred (fun i => v∈@scope V q (ms i))) :
    (@Finset.filter I _ dp (@univ I a)).card ≤ (@Finset.filter I _ dq (@univ I b)).card := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim p q
  cases Subsingleton.elim dp dq
  exact le_rfl

private theorem uniform_query (k : ℕ) : ∃ N : ℕ, ∀ n≥N,
    ∀ (I : Type) [Fintype I] [LinearOrder I] (ms : I → Finset (Finset (Fin n))),
    Fintype.card I≤6*n → (∀ i,(scope (ms i)).card≤SparseLeafScale.rowLimit n k) → admits ms := by
  obtain ⟨A,e,grow⟩ := SparseLeafScale.uniform k
  obtain ⟨N,accept⟩ := uniform_preflight 6 A e
  refine ⟨max 20 N,?_⟩
  intro n hn I _ _ ms cnt rows h K
  have pos : 0<n := by have := le_of_max_le_left hn; omega
  obtain ⟨r,c,rdeg,cdeg⟩ := branch_bounds ms h _ pos cnt rows
  have size : n≤groupSize n := by
    simpa [groupSize] using Nat.mul_le_mul_left n (Nat.le_max_left 1 ((max 1 (n-1).size)-1).size)
  let p : DecidableEq (F ms) := LinearOrder.toDecidableEq
  let q : DecidableEq (F ms) := fun a b => Subtype.instDecidableEq a b
  refine accept n (le_of_max_le_right hn) (groupSize n) size _ _ (branchRows ms h) r c ?_ ?_ K
  · intro i
    exact (row_transfer p q (branchRows ms h i)).trans ((rdeg i).trans (grow n))
  · intro v
    refine le_trans ?_ ((cdeg v).trans (grow n))
    exact col_transfer _ _ p q (branchRows ms h) v _ _

/-- A common cutoff for all legal width-k roots, reached nontrivial leaves,
Tanner matrices, greedy trials, heavy assignments and degree caps. -/
theorem reachable_preflight (k : ℕ) (hk : 2≤k) : ∃ N : ℕ, ∀ n≥N,
    ∀ {root S : ClauseSet} {ss : List ClauseSet}, bounded n root → width k root →
    Reach (parameter n k) root (S::ss) → pick S (parameter n k)=none → ∅∉S →
    ∀ (hm : 0<S.card) (hb : 0<occurrence n k) (base : List (Row S.card)),
    TannerProgram.matrix hm hb=some base →
    ∀ (indices : List (Index S.card (TannerProgram.budget S.card (occurrence n k)))),
    indices.length≤3*n → admits (system S n base indices) := by
  obtain ⟨N,accept⟩ := uniform_query k
  refine ⟨max 20 N,?_⟩
  intro n hn root S ss valid small reach stop nonempty hm hb base mat indices steps
  have pos : 0<n := by have := le_of_max_le_left hn; omega
  have admissible : 2≤parameter n k := (SparseParameter.first_trial k 1 (denominator n) hk (by decide)).1
  have legal := reachable_bounded admissible valid reach S (List.mem_cons_self ..)
  have wid := reachable_width admissible small reach S (List.mem_cons_self ..)
  have density : S.card≤occurrence n k*n := SparseQueryShape.leaf_density S legal nonempty wid stop admissible
  obtain ⟨cnt,rows⟩ := SparseQueryShape.query_bounds S pos hb hm wid density base mat indices steps
  let ms := system S n base indices
  have rc : Fintype.card (Fin (rowList indices ++base).length)≤6*n := by simpa using cnt
  have cap : ∀ i,(scope (ms i)).card≤SparseLeafScale.rowLimit n k :=
    fun i => (rows i).trans (SparseLeafScale.row_cap density)
  exact accept n (le_of_max_le_right hn) _ ms rc cap

end
end ModeCount.SparseReachableAdmission
