import ModeCount.SourceSparseDispatch
import ModeCount.TannerReduction
import ModeCount.TannerUnits

namespace ModeCount.TannerDIMACS
open Finset SourceCNF
open scoped Classical
noncomputable section
variable {n : ℕ}

def maxWidth (rows : List (List ℤ)) := rows.toFinset.sup List.length

/-- Normalization retains the original variable count. The bounded and unit
branches use direct assignment bits and forced signs respectively. -/
def sparse (n : ℕ) (rows : List (List ℤ)) : ℕ :=
  if rows=[] then 2^n else if []∈rows then 0 else
  if small : n<20 then FixedDensityCount.direct (n:=n) rows else
  if wide : 2 ≤ maxWidth rows then TannerReduction.scheduled n _ (by omega) wide rows
  else TannerUnits.count n rows

private theorem sparse_count (rows : List (List ℤ)) (valid : DIMACSBody.valid n rows) :
    sparse n rows=Nat.card {x : Fin n → Bool // rawHolds (lookup n x) rows} := by
  unfold sparse
  split
  · rename_i h
    simp [h,rawHolds]
  split
  · rename_i h
    letI : IsEmpty {x : Fin n → Bool // rawHolds (lookup n x) rows} :=
      ⟨fun x => by obtain ⟨_,hz,_⟩ := x.property _ h; simpa using hz⟩
    simp
  split
  · exact FixedDensityCount.direct_count _
  split
  · exact TannerReduction.scheduled_count _ _ _ _ rows valid
  · rename_i h
    apply TannerUnits.exact_count _ valid
    intro r hr
    have le : r.length ≤ maxWidth rows := Finset.le_sup (f:=List.length) (List.mem_toFinset.mpr hr)
    omega

def dispatch (n : ℕ) (raw : List (List ℤ)) (valid : DIMACSBody.valid n raw) : ℕ :=
  match selectBranch n raw.length with
  | .clause => FixedDensityProgram.count raw valid
      (FieldControl.field (CNFOrdered.size n (CNFPositions.canonical raw)) (Nat.le_max_left ..))
  | .bounded | .parity => sparse n (CNFPositions.canonical raw)

theorem dispatch_count (raw : List (List ℤ)) (valid : DIMACSBody.valid n raw) :
    dispatch n raw valid=Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} := by
  have normalized : sparse n (CNFPositions.canonical raw)=
      Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} := by
    rw [sparse_count _ (CNFPositions.canonical_valid raw valid)]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (CNFPositions.canonical_iff raw valid)
  unfold dispatch
  cases selectBranch n raw.length
  · exact normalized
  · exact FixedDensityProgram.count_correct _ _ _
  · exact normalized

def runText (text : String) : Option ℕ := do
  let (n,rows) ← DIMACSText.read text
  if valid : DIMACSBody.valid n rows then some (dispatch n rows valid) else none

/-- On any legal file the mathematical dispatcher returns all models over
the declared variables. No density, field, distance or leaf oracle is input. -/
theorem exact_count (text : String) (raw : List (List ℤ)) (input : DIMACSText.denotes text n raw) :
    runText text=some (Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw}) := by
  obtain ⟨chunks,header,tokens,valid⟩ := input
  have read := (DIMACSText.read_iff text n raw).mpr ⟨chunks,header,tokens,valid⟩
  simp [runText,read,valid,dispatch_count]

theorem rejected_text (text : String) (bad : ∀ n raw,¬DIMACSText.denotes text n raw) :
    runText text=none := by
  cases h : DIMACSText.read text with
  | none => simp [runText,h]
  | some pair =>
    obtain ⟨n,raw⟩ := pair
    exact (bad n raw ((DIMACSText.read_iff text n raw).mp h)).elim

end
end ModeCount.TannerDIMACS
