import ModeCount.GroupedWireBudget

namespace ModeCount.SparseBranchProgram
open Finset SparseQueryValue SparseGroupedWords SparseGroupedNetwork
open scoped Classical
noncomputable section

/-- Grouping partitions every actual incidence exactly once. -/
theorem total_block_size {I V G H : Type}
    [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
    [Fintype G] [LinearOrder G] [Fintype H] [LinearOrder H]
    (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H) :
    ∑ b, size ms rg cg b = ∑ i, (scope (ms i)).card := by
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (SparseGroupedCount.label ms rg cg))
  simpa only [size,SparseGroupedCount.Block,SparseGroupedCount.Inc,Fintype.card_sigma,
    Fintype.card_coe] using e

/-- Uniform scale for every retained degree array of an actual sparse branch.
The analytic degree cap dominates the executable cap even when normalization
removes every monomial of the original maximum degree. -/
theorem bounded_family_scale {I V : Type} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
    (ms : I → Finset (Finset V)) (n lam nu k c : ℕ) (hn : 20≤n) (hnu : 2≤nu)
    (hl : lam≤2^nu) (rows : Fintype.card I≤c*n) (terms : ∀ i, (ms i).card≤lam^c)
    (width : ∀ i m, m∈ms i → m.card≤k)
    (rg : I → Fin (SparseSourceGroups.parts n)) (cg : V → Fin (SparseSourceGroups.parts n))
    (d : Degrees (size ms rg cg)) (keep : GroupedSource.accepts (∑ b, (d b).val)
        (GroupedSource.cap (maxDegree ms) (Fintype.card I) (GroupedSource.precision n))) :
    scale (Fintype.card (Wire d)) n (n*nu) ≤ 1+2*k*(c+2)*(c+1) := by
  classical
  let C := 1+2*k*(c+2)*(c+1)
  have small (i : I) : (scope (ms i)).card ≤ k*lam^c := by
    unfold scope
    calc _ ≤ ∑ m ∈ ms i, m.card := card_biUnion_le
         _ ≤ ∑ _ ∈ ms i, k := sum_le_sum fun m hm => width i m hm
         _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right k (terms i)
  have inc : ∑ b, size ms rg cg b ≤ c*k*n*lam^c := by
    rw [total_block_size]
    calc _ ≤ ∑ _i : I, k*lam^c := sum_le_sum fun i _ => small i
         _ = Fintype.card I*(k*lam^c) := by simp
         _ ≤ (c*n)*(k*lam^c) := Nat.mul_le_mul_right _ rows
         _ = _ := by ring
  have degree : maxDegree ms ≤ k :=
    Finset.sup_le (fun i _ => Finset.sup_le (fun m hm => width i m hm))
  have cap : ∑ b, (d b).val ≤ k*((c+2)*n) := by
    apply keep.trans
    unfold GroupedSource.cap GroupedSource.precision
    simp only [Nat.add_sub_cancel]
    apply Nat.mul_le_mul degree
    rw [Nat.add_mul]; omega
  have w := uniform_wire_constant n lam nu k c (k*(c+2)*n) hn (by omega) hl
    (by rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ (by omega)) le_rfl
    _ d inc (by simpa [Nat.mul_assoc] using cap)
  have sizeBound : n+1 ≤ C*(n*nu) := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0<C by dsimp [C]; omega))
    nlinarith [Nat.mul_le_mul_left n hnu]
  unfold scale
  apply max_le (by omega)
  apply (ceilDiv_le_iff_le_mul (by positivity : 0<n*nu)).mpr
  rw [Nat.mul_comm]
  exact max_le w sizeBound

end
end ModeCount.SparseBranchProgram
