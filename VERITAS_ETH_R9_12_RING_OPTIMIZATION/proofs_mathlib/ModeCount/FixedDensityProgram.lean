import ModeCount.CNFOrderedCount
import ModeCount.CNFNumbering
import ModeCount.CNFField
import ModeCount.FixedDensityCount

namespace ModeCount.FixedDensityProgram
open CNFChain CNFOrdered SourceCNF Creation Hermite Polynomial
open scoped Classical Polynomial
noncomputable section

variable {n : ℕ} (rows : List (List ℤ)) (ok : DIMACSBody.valid n rows)
    (field : CNFField.Data (size n rows))

/-- Model the admitted contraction call, using source wire IDs, clause and
equality port lists, the two size parameters computed by encode, and the
default weight schedule. Read the actual low coordinate at precision n+1. -/
def orderedWord : ℕ :=
  let G := layout (@CNFPositions.uses rows n) (CNFPositions.owner rows) (CNFPositions.sign rows)
  let segments := segmentOrder rows ok
  let ids := (halvesOrder segments).number
  let N := parent G ids (rowOrder (n:=n) rows) segments
  let value := OrderedRoot.contract (p:=n+1) N (entry G ids _) (size n rows) (sizeConstant rows)
    field.monic field.positive field.irreducible field.degree (ell:=1) (by decide)
    Numbering.ofFinite false (wire_room rows ok)
  let monic := (field.monic.map (Int.castRingHom twoIntegral)).map (reduceScalar (n+1))
  (canonicalWord (n+1) (coordinate monic value 0 0)).val

theorem orderedWord_eq :
    orderedWord rows ok field =
      routedWord (@CNFPositions.uses rows n) (CNFPositions.owner rows) (CNFPositions.sign rows)
        (size n rows) (sizeConstant rows) field.monic field.positive field.irreducible field.degree
        Numbering.ofFinite false := by
  rw [routedWord_value]
  unfold orderedWord
  dsimp only
  rw [ordered_contraction _ _ _ _ (Nat.zero_lt_succ _) (wire_room rows ok)
    field.monic field.positive field.irreducible field.degree Numbering.ofFinite false]
  let hm := field.monic.map (Int.castRingHom twoIntegral)
  rw [reduce_coordinate (reduceScalar (n+1)) hm 1,base_coordinate hm
    (by rw [field.monic.natDegree_map]; exact field.positive)]

/-- The degree exception enumerates assignment bits. The admitted path uses
the ordered tensor executor. Both immediate returns preserve declared slots. -/
def count (raw : List (List ℤ)) (valid : DIMACSBody.valid n raw)
    (field : CNFField.Data (size n (CNFPositions.canonical raw))) : ℕ :=
  let rows := CNFPositions.canonical raw
  let freq := @CNFPositions.uses rows n
  let G := layout freq (CNFPositions.owner rows) (CNFPositions.sign rows)
  if rows=[] then 2^n else if []∈rows then 0 else
  if degreeOK (rootInput G field.poly (n+1)) (degreeLimit (size n rows)) then
    recover (orderedWord rows (CNFPositions.canonical_valid raw valid) field)
      (Fintype.card (Unused freq)) (n+1)
  else FixedDensityCount.direct (n:=n) rows

theorem count_correct (raw : List (List ℤ)) (valid : DIMACSBody.valid n raw)
    (field : CNFField.Data (size n (CNFPositions.canonical raw))) :
    count raw valid field = Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} := by
  have correct := FixedDensityCount.count_correct (n:=n) _ (sizeConstant (CNFPositions.canonical raw))
    field.monic field.positive field.irreducible field.degree Numbering.ofFinite false raw valid
  simpa only [count,orderedWord_eq,FixedDensityCount.count,FixedDensityCount.viaNetwork] using correct

/-- The well-defined total field choice removes the caller-supplied polynomial
and numbering from the mathematical file-to-count statement. -/
def runText (density : Option ℕ) (text : String) : Option ℕ := do
  let (n,raw) ← DIMACSText.read text
  if density.any (fun d => decide (raw.length>d*n)) then none
  else if valid : DIMACSBody.valid n raw then
    let field := Classical.choice (CNFField.available (size n (CNFPositions.canonical raw)) (Nat.le_max_left ..))
    some (count raw valid field)
  else none

theorem exact_count (density : Option ℕ) (text : String) (raw : List (List ℤ))
    (input : DIMACSText.denotes text n raw) :
    runText density text =
      if density.any (fun d => decide (raw.length>d*n)) then none
      else some (Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw}) := by
  obtain ⟨chunks,header,tokens,valid⟩ := input
  have parsed := (DIMACSText.read_iff text n raw).mpr ⟨chunks,header,tokens,valid⟩
  simp [runText,parsed,valid,count_correct]

theorem rejected_text (density : Option ℕ) (text : String)
    (bad : ∀ n rows, ¬DIMACSText.denotes text n rows) : runText density text=none := by
  cases h : DIMACSText.read text with
  | none => simp [runText,h]
  | some input =>
    obtain ⟨n,raw⟩ := input
    exact (bad n raw ((DIMACSText.read_iff text n raw).mp h)).elim

end
end ModeCount.FixedDensityProgram
