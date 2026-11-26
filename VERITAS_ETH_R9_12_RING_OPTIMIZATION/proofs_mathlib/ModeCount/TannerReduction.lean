import ModeCount.TannerClause
import ModeCount.TannerProgram

namespace ModeCount.TannerReduction
open Finset SourceCNF SparseTraversal SparseGreedyCount TannerProgram TannerClause
open scoped Classical
noncomputable section
variable {n : ℕ}

def scored (n B : ℕ) (hn : 0<n) (hb : 0<B) (S : ClauseSet)
    (size : ℕ) (hs : 2 ≤ size) (strong : Bool) : Option ℕ :=
  if ∅∈S then some 0 else if hm : 0<S.card then
    TannerProgram.leaf hm hb (fun j => (positive n (allRows S j)).sort)
      (fun j => negative n (allRows S j)) size hs strong
  else some (2^n)

theorem leaf_count (S : ClauseSet) (ok : bounded n S) (B : ℕ) (hn : 0<n) (hb : 0<B)
    (size : ℕ) (hs : 2 ≤ size) (strong : Bool) :
    scored n B hn hb S size hs strong=some (modelCount n S) := by
  unfold scored
  by_cases dead : ∅∈S
  · letI : IsEmpty {f : Fin n → Bool // setHolds (lookup n f) S} :=
      ⟨fun f => by obtain ⟨z,hz,_⟩ := f.property _ dead; simpa using hz⟩
    simp [dead,modelCount]
  rw [if_neg dead]
  split
  · rename_i hm
    rw [TannerProgram.exact_count hn hm hb]
    exact congrArg some (TannerClause.value S ok)
  · rename_i h
    have empty : S=∅ := card_eq_zero.mp (by omega)
    simp [empty,modelCount,setHolds]

/-- Use the same finite numerical parity reduction at every terminal formula.
The search is total at positive mathematical parameters, so the option here
can be read with any default without changing the result. -/
def run (n k B : ℕ) (hn : 0<n) (hk : 2≤k) (hb : 0<B) (raw : List (List ℤ))
    (size : ℕ) (hs : 2 ≤ size) (strong : Bool) :=
  let M := parameter n k
  walk (fun S => (scored n B hn hb S size hs strong).getD 0) M
    (SparseParameter.first_trial k 1 (denominator n) hk (by decide)).1 [antichain (initial raw)]

theorem exact_count (n k B : ℕ) (hn : 0<n) (hk : 2≤k) (hb : 0<B) (raw : List (List ℤ))
    (valid : DIMACSBody.valid n raw) (size : ℕ) (hs : 2 ≤ size) (strong : Bool) :
    run n k B hn hk hb raw size hs strong=Nat.card {f : Fin n → Bool //rawHolds (lookup n f) raw} := by
  rw [←SparseTraversal.scheduled_count n k hk raw valid]
  unfold run SparseTraversal.count
  dsimp only
  have start : ∀ S∈[antichain (initial raw)],bounded n S := by
    intro S h
    obtain rfl := List.mem_singleton.mp h
    intro C hc z hz
    have member := (mem_filter.mp (mem_filter.mp hc).1).1
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact valid row hr z (List.mem_toFinset.mp hz)
  have admissible : 2≤parameter n k := (SparseParameter.first_trial k 1 (denominator n) hk (by decide)).1
  exact (walk_count n (parameter n k) admissible _ (fun S => (scored n B hn hb S size hs strong).getD 0)
    (fun S ok _ => by rw [leaf_count S ok]; rfl) start).trans
    (walk_count n (parameter n k) admissible _ (SparseTraversal.leaf n)
      (fun _ ok _ => SparseTraversal.leaf_count ok) start).symm

def occurrence (n k : ℕ) := 2*∑ j ∈ range k,(parameter n k)^j

private theorem occ_pos (n k : ℕ) (hk : 2≤k) : 0<occurrence n k := by
  have term := Finset.single_le_sum (f:=fun j => (parameter n k)^j)
    (fun j _ => Nat.zero_le _) (show 0∈range k by simp; omega)
  simp only [pow_zero] at term
  unfold occurrence
  omega

def groupSize (n : ℕ) := n*max 1 ((max 1 (n-1).size)-1).size

private theorem size_ok (n : ℕ) (hn : 20≤n) : 2≤groupSize n := by
  unfold groupSize
  have h := Nat.mul_le_mul_left n (Nat.le_max_left 1 ((max 1 (n-1).size)-1).size)
  simpa only [Nat.mul_one] using (show 2≤n*1 from by omega).trans h

def scheduled (n k : ℕ) (hn : 20≤n) (hk : 2≤k) (raw : List (List ℤ)) :=
  run n k (occurrence n k) (by omega) hk (occ_pos n k hk) raw (groupSize n) (size_ok n hn) false

/-- Exact model count on the arbitrary-density branch with the selected
occurrence bound, sparse-query group size, and ordinary mode weights. -/
theorem scheduled_count (n k : ℕ) (hn : 20≤n) (hk : 2≤k) (raw : List (List ℤ))
    (valid : DIMACSBody.valid n raw) :
    scheduled n k hn hk raw =
      Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} :=
  exact_count _ _ _ _ _ _ _ valid _ _ _

end
end ModeCount.TannerReduction
