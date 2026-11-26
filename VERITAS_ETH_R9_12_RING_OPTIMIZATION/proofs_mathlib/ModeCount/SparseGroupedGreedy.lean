import ModeCount.SparseGreedyCount
import ModeCount.SparseSourceGroups

namespace ModeCount.SparseGroupedGreedy
open Finset GreedyHashes ClauseParity SparseGreedyCount
open scoped Classical
noncomputable section
variable {n m P : ℕ} (base : List (Row m))

/-- Compute the parity score by constructing and contracting the indexed
networks. Empty groups retain their unique zero-bit assignment. -/
def score (clauses : Fin m → List (Monomial n)) (indices : List (Index m P))
    (s : ℕ) (hs : 2 ≤ s) (strong : Bool) : ℕ :=
  let rows := rowList indices++base
  let sys := fun j : Fin rows.length => equation clauses (rows.get j)
  SparseSourceGroups.run sys n s hs strong

private theorem same (clauses : Fin m → List (Monomial n))
    (s : ℕ) (hs : 2 ≤ s) (strong : Bool) :
    (fun indices : List (Index m P) => score base clauses indices s hs strong)=
      SparseGreedyCount.score clauses base := by
  funext indices
  simp [score,SparseGreedyCount.score,SparseSourceGroups.exact_count,SparseQueryValue.stored_exact_count]

theorem signed_count (pos : Fin m → List (Fin n)) (neg : Fin m → Monomial n)
    (hn : 0<n) (hp : 0<P) (short : m≤P)
    (order : List (Index m P)) (hne : order≠[]) (all : ∀ j,j∈order)
    (s : ℕ) (hs : 2 ≤ s) (strong : Bool) :
    let terms := fun j => expand (pos j) [neg j]
    let query := fun indices => score base terms indices s hs strong
    query (rounds order hne query (3*n))=
      (univ.filter fun x : Assignment n => ∀ j,¬((∀ i∈pos j,i∉x) ∧ (∀ i∈neg j,i∈x))).card := by
  let terms := fun j => expand (pos j) [neg j]
  let query := fun indices : List (Index m P) => score base terms indices s hs strong
  change query (rounds order hne query (3*n))=_
  rw [show query=SparseGreedyCount.score terms base from same base terms s hs strong]
  exact SparseGreedyCount.signed_count base pos neg hn hp short order hne all

end
end ModeCount.SparseGroupedGreedy
