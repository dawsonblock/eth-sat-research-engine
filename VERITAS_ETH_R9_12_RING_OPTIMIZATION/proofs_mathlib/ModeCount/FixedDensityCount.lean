import ModeCount.CNFReadback
import ModeCount.CNFPositions
import ModeCount.DIMACSText
import ModeCount.AdmissiblePath

namespace ModeCount.FixedDensityCount
open CNFChain SourceCNF Creation Hermite Polynomial
open scoped Classical Polynomial
noncomputable section

variable {n : ℕ} {f : ℤ[X]} (s K : ℕ) (mf : f.Monic) (pos : 0 < f.natDegree)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree = ↑(4*(s-1).size : ℕ))
    (number : (T : Input (integralPolynomial f) 1) → Numbering T) (strong : Bool)

/-- Count from the chain built by the canonical normalized rows. Arity zero
is allowed in the mathematics; the executable handles the trivial cases first. -/
def viaNetwork (raw : List (List ℤ)) : ℕ :=
  let rows := CNFPositions.canonical raw
  let freq := @CNFPositions.uses rows n
  let word := routedWord freq (CNFPositions.owner rows) (CNFPositions.sign rows)
    s K mf pos irr degree number strong
  recover word (Fintype.card (Unused freq)) (n+1)

theorem network_count (raw : List (List ℤ)) (ok : DIMACSBody.valid n raw) :
    viaNetwork (n:=n) s K mf pos irr degree number strong raw =
      Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} := by
  let rows := CNFPositions.canonical raw
  let freq := @CNFPositions.uses rows n
  unfold viaNetwork
  dsimp only
  rw [routed_integer_count]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  exact (CNFPositions.satisfies_iff rows (CNFPositions.canonical_valid _ ok) x).trans
    (CNFPositions.canonical_iff _ ok x)

/-- All legal token bodies with the declared count have an exact numerical
result after normalization, subdivision, recursive contraction and readback. -/
theorem parsed_count (k : ℕ) (tokens : List ℤ) (raw : List (List ℤ))
    (parsed : DIMACSBody.scan n k [] tokens=some raw) :
    viaNetwork (n:=n) s K mf pos irr degree number strong raw =
      Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} :=
  network_count s K mf pos irr degree number strong raw
    ((DIMACSBody.parse_iff n k tokens raw).mp parsed).2.1

/-- Enumeration by the low-order assignment bits used by the degree exception. -/
def direct (raw : List (List ℤ)) : ℕ :=
  ∑ w : Fin (2^n), if rawHolds (lookup n (PacketAddress.bits n w)) raw then 1 else 0

theorem direct_count (raw : List (List ℤ)) : direct (n:=n) raw =
    Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  exact Fintype.sum_equiv (PacketAddress.bits n) _ _ (fun _ => rfl)

/-- Match the two trivial returns and the degree exception. The degree test
counts edge identities in each endpoint fiber. -/
def count (raw : List (List ℤ)) : ℕ :=
  let rows := CNFPositions.canonical raw
  let freq := @CNFPositions.uses rows n
  let G := layout freq (CNFPositions.owner rows) (CNFPositions.sign rows)
  if rows=[] then 2^n else if []∈rows then 0 else
  if degreeOK (rootInput G f (n+1)) (degreeLimit s) then
    viaNetwork (n:=n) s K mf pos irr degree number strong raw
  else direct (n:=n) rows

theorem count_correct (raw : List (List ℤ)) (ok : DIMACSBody.valid n raw) :
    count (n:=n) s K mf pos irr degree number strong raw =
      Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} := by
  classical
  have norm : Nat.card {x : Fin n → Bool // rawHolds (lookup n x) (CNFPositions.canonical raw)} =
      Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} :=
    Nat.card_congr (Equiv.subtypeEquivRight (CNFPositions.canonical_iff raw ok))
  dsimp only [count]
  split_ifs with empty impossible active
  · rw [←norm,empty]
    simp [rawHolds,Nat.card_eq_fintype_card]
  · rw [←norm]
    have none (x : Fin n → Bool) : ¬rawHolds (lookup n x) (CNFPositions.canonical raw) := by
      intro satisfied
      simpa using satisfied [] impossible
    simp [none]
  · exact network_count s K mf pos irr degree number strong raw ok
  · exact (direct_count _).trans norm

/-- Run the text parser and the model of a successful fixed-density count.
The optional density guard acts on the declared clauses before normalization. -/
def fromText (density : Option ℕ) (text : String) : Option ℕ := do
  let (n,raw) ← DIMACSText.read text
  if density.any (fun d => decide (raw.length > d*n)) then none
  else some (count (n:=n) s K mf pos irr degree number strong raw)

theorem text_count (density : Option ℕ) (text : String) (raw : List (List ℤ))
    (input : DIMACSText.denotes text n raw) :
    fromText s K mf pos irr degree number strong density text =
      if density.any (fun d => decide (raw.length > d*n)) then none
      else some (Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw}) := by
  obtain ⟨chunks,header,tokens,valid⟩ := input
  have parsed := (DIMACSText.read_iff text n raw).mpr ⟨chunks,header,tokens,valid⟩
  simp [fromText,parsed,count_correct _ _ _ _ _ _ _ _ raw valid]

end
end ModeCount.FixedDensityCount
