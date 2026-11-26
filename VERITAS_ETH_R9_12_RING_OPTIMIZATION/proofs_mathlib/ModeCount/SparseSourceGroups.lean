import ModeCount.SparseBranchProgram

namespace ModeCount.SparseSourceGroups
open Finset SparseQueryValue CNFOrdered
open scoped Classical
noncomputable section

private theorem exists_parts (n : ℕ) : ∃ j, n≤(j+1)^4 := by
  exact ⟨n, by nlinarith [Nat.zero_le (n^4),Nat.zero_le (n^3),Nat.zero_le (n^2)]⟩

/-- The source starts at one and stops at the first J with J^4 ≥ n. -/
def parts (n : ℕ) := Nat.find (exists_parts n)+1

theorem first_parts (n : ℕ) : 0<parts n ∧ n≤(parts n)^4 ∧
    ∀ j,0<j → j<parts n → j^4<n := by
  refine ⟨Nat.zero_lt_succ _,Nat.find_spec (exists_parts n),?_⟩
  intro j pos small
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt pos)
  have earlier : q<Nat.find (exists_parts n) := by simpa [parts] using small
  exact Nat.lt_of_not_ge (Nat.find_min (exists_parts n) earlier)

def blockSize (t J : ℕ) (g : Fin J) := t/J + if g.val<t%J then 1 else 0

private theorem total (t J : ℕ) (pos : 0<J) :
    (Ordinals (blockSize t J)).values.length=t := by
  have eq := Fintype.card_congr (Ordinals (blockSize t J)).number
  simp only [Fintype.card_fin,Fintype.card_sigma] at eq
  rw [eq]
  simp only [blockSize,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole,
    Fin.card_filter_val_lt,min_eq_right (Nat.mod_lt _ pos).le]
  simpa [Nat.cast_id,add_comm] using Nat.mod_add_div t J

/-- The increasing input position chooses the first coordinate in the
concatenation of the J contiguous blocks, as in _blocks. -/
def group (T : Type) [Fintype T] [LinearOrder T] (n : ℕ) (x : T) : Fin (parts n) :=
  let t := Fintype.card T
  let ord := Ordinals (blockSize t (parts n))
  let offset := (Fintype.orderIsoFinOfCardEq T rfl).symm x
  (ord.number (Fin.cast (total t (parts n) (first_parts n).1).symm offset)).1

variable {I V : Type} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]

def run (ms : I → Finset (Finset V)) (n s : ℕ) (hs : 2 ≤ s) (strong : Bool) :=
  SparseBranchProgram.run ms (group I n) (group V n) n s hs strong

theorem exact_count (ms : I → Finset (Finset V)) (n s : ℕ) (hs : 2 ≤ s)
    (enough : Fintype.card V≤n) (strong : Bool) :
    run ms n s hs strong=(models ms).card :=
  SparseBranchProgram.exact_count _ _ _ _ _ _ enough _

end
end ModeCount.SparseSourceGroups
