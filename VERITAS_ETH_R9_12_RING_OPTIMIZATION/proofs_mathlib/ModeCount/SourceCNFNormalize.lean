import Mathlib.Data.Finset.Insert
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.SplitIfs

namespace ModeCount.SourceCNF
open scoped Classical

/-- Finsets interpret Python's sets and canonical sorted tuples extensionally. -/
def normalizeFrom : List (List ℤ) → Finset (Finset ℤ) → Finset (Finset ℤ)
  | [], acc => acc
  | row :: rest, acc =>
    let terms := row.toFinset
    if ∃ z ∈ terms, -z ∈ terms then normalizeFrom rest acc
    else if terms = ∅ then {∅}
    else normalizeFrom rest (insert terms acc)

def litHolds (assignment : ℕ → Bool) (z : ℤ) : Prop :=
  assignment z.natAbs = decide (0 < z)

def rawHolds (assignment : ℕ → Bool) (rows : List (List ℤ)) : Prop :=
  ∀ row ∈ rows, ∃ z ∈ row, litHolds assignment z

def setHolds (assignment : ℕ → Bool) (rows : Finset (Finset ℤ)) : Prop :=
  ∀ row ∈ rows, ∃ z ∈ row, litHolds assignment z

private theorem complementary (x : ℕ → Bool) (z : ℤ) (nz : z ≠ 0) :
    litHolds x z ∨ litHolds x (-z) := by
  unfold litHolds
  rw [Int.natAbs_neg]
  by_cases hp : 0 < z
  · cases x z.natAbs <;> simp [hp]
    omega
  · cases x z.natAbs <;> simp [hp]
    omega

theorem normalizeFrom_correct (x : ℕ → Bool) (rows : List (List ℤ))
    (legal : ∀ row ∈ rows, ∀ z ∈ row, z ≠ 0) (acc : Finset (Finset ℤ)) :
    setHolds x (normalizeFrom rows acc) ↔ setHolds x acc ∧ rawHolds x rows := by
  induction rows generalizing acc with
  | nil => simp [normalizeFrom,rawHolds]
  | cons row rest ih =>
    have tailLegal : ∀ c ∈ rest, ∀ z ∈ c, z ≠ 0 := fun c hc => legal c (by simp [hc])
    have split : rawHolds x (row :: rest) ↔
        (∃ z ∈ row, litHolds x z) ∧ rawHolds x rest := by simp [rawHolds]
    rw [split]
    dsimp only [normalizeFrom]
    split_ifs with taut empty
    · obtain ⟨z,hz,hn⟩ := taut
      have hrow : ∃ z ∈ row, litHolds x z := by
        have a := List.mem_toFinset.mp hz
        have b := List.mem_toFinset.mp hn
        rcases complementary x z (legal row (by simp) z a) with h | h
        · exact ⟨z,a,h⟩
        · exact ⟨-z,b,h⟩
      simp [ih tailLegal,hrow]
    · have hr : row = [] := by simpa using empty
      simp [hr,setHolds]
    · rw [ih tailLegal]
      simp [setHolds, and_assoc, and_comm]

/-- All declared slots are retained on both sides, including variables whose
only occurrences were in tautologies. DIMACS indices begin at one. -/
def lookup (n : ℕ) (bits : Fin n → Bool) (v : ℕ) : Bool :=
  if h : v-1 < n then bits ⟨v-1,h⟩ else false

theorem normalize_count (n : ℕ) (rows : List (List ℤ))
    (legal : ∀ row ∈ rows, ∀ z ∈ row, z ≠ 0) :
    Nat.card {x : Fin n → Bool // rawHolds (lookup n x) rows} =
      Nat.card {x : Fin n → Bool // setHolds (lookup n x) (normalizeFrom rows ∅)} := by
  have same : (fun x : Fin n → Bool => rawHolds (lookup n x) rows) =
      (fun x => setHolds (lookup n x) (normalizeFrom rows ∅)) := by
    funext x
    apply propext
    rw [normalizeFrom_correct _ _ legal]
    simp [setHolds]
  rw [same]

end ModeCount.SourceCNF
