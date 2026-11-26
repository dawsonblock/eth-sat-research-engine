import ModeCount.TannerSearch
import ModeCount.TannerGreedy

namespace ModeCount.TannerProgram
open Finset TannerWalsh TannerChecks TannerSearch TannerGreedy GreedyHashes SparseGreedyCount ClauseParity
open scoped Classical
noncomputable section
variable {n m B : ℕ}

def matrix (hm : 0 < m) (hb : 0<B) : Option (List (Row m)) := do
  let d := degree m B
  let L := 100*B*m.size
  let rows ← localSearch (checks d B) d L
  let s ← shiftSearch (width m B hm hb) d L
  return initial s rows (room hm hb)

def budget (m B : ℕ) := 20000*B^2*m.size^2

def digits {m P : ℕ} (j : Index m P) :=
  let r := (candidates m P).get j
  List.zipWith (fun (i : Fin m) (b : Bool) => 2*i.val+b.toNat) r.1 r.2

def order (m B : ℕ) := (List.finRange (candidates m (budget m B)).length).mergeSort
  (fun i j => decide (digits i ≤ digits j))

private theorem complete (m B : ℕ) (j : Index m (budget m B)) : j∈order m B := by simp [order]

private theorem nonempty (hm : 0 < m) (B : ℕ) : order m B≠[] := by
  intro h
  have same := congrArg List.length h
  simp only [order,List.length_mergeSort,List.length_finRange,List.length_nil,candidates_length] at same
  exact (Nat.ne_zero_of_lt (by positivity : 0<(2*m)^budget m B)) same

def leaf (hm : 0 < m) (hb : 0<B) (pos : Fin m → List (Fin n)) (neg : Fin m → Monomial n)
    (size : ℕ) (hs : 2 ≤ size) (strong : Bool) : Option ℕ := do
  let base ← matrix hm hb
  let terms := fun j => expand (pos j) [neg j]
  let query := fun idx : List (Index m (budget m B)) => SparseGroupedGreedy.score base terms idx size hs strong
  return query (rounds (order m B) (nonempty hm B) query (3*n))

/-- Every nonzero word in the kernel of the concrete first accepted matrix
has the required distance, without supplying a matrix or a shift list. -/
theorem matrix_distance (hm : 0 < m) (hb : 0<B) :
    ∃ base, matrix hm hb=some base ∧ ∀ W : Finset (Fin m), W.Nonempty →
      (∀ r∈base,passes (fun j => decide (j∈W)) r=true) → m≤budget m B*W.card := by
  obtain ⟨R,rhit,ok⟩ := local_result hm hb
  obtain ⟨s,shit,bias⟩ := shift_result hm hb
  refine ⟨initial s R (room hm hb),by simp [matrix,rhit,shit],?_⟩
  intro W nz pass
  apply distance hb (Nat.size_pos.mpr hm) (show 0<degree m B by
    have := Nat.size_pos.mpr hm; unfold degree; positivity) (room hm hb) bias ok W nz
  intro side u r
  have h := (passes_mask _ _).mp (pass _ (member s R (room hm hb) side u r))
  simpa [support] using h

theorem exact_count (hn : 0<n) (hm : 0 < m) (hb : 0<B)
    (pos : Fin m → List (Fin n)) (neg : Fin m → Monomial n)
    (size : ℕ) (hs : 2 ≤ size) (strong : Bool) :
    leaf hm hb pos neg size hs strong=some
      (univ.filter fun x : Assignment n => ∀ j,¬((∀ i∈pos j,i∉x) ∧ (∀ i∈neg j,i∈x))).card := by
  obtain ⟨R,rhit,ok⟩ := local_result hm hb
  obtain ⟨s,shit,bias⟩ := shift_result hm hb
  have hd : 0<degree m B := by have := Nat.size_pos.mpr hm; unfold degree; positivity
  have count := TannerGreedy.signed_count hb (Nat.size_pos.mpr hm) hd hn (room hm hb)
    bias ok pos neg (order m B) (nonempty hm B) (complete m B) size hs strong
  have mat : matrix hm hb=some (initial s R (room hm hb)) := by simp [matrix,rhit,shit]
  unfold leaf
  rw [mat]
  exact congrArg some count

end
end ModeCount.TannerProgram
