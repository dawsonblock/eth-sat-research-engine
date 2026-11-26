import ModeCount.FieldSearchCost
import ModeCount.FieldControl

namespace ModeCount.FieldBudget
open BinaryPolynomial FieldKernelCost FieldSearchCost FieldSourceExpr FieldControl

def loopUse (f d x : ℕ) : ℕ → ℕ → ℕ → Usage
  | 0, _, _ => scalar (12*(d+2)) (8*(d+2))
  | n+1,k,y =>
    let here := stage f d x y (k+1)
    let z := square y f
    if due d (k+1) && reject z x f then here
    else seq 0 here (loopUse f d x n (k+1) z)

def stepWork (d : ℕ) := stageWork d + 12*(d+2)
def stepSpace (d : ℕ) := stageSpace d + 8*(d+2)

theorem loop_cost (f d x n k y : ℕ) (hf : f ≠ 0) (deg : f.size=d+1)
    (hx : x.size ≤ d) (hy : y.size ≤ d) (remaining : k+n ≤ d) :
    (loopUse f d x n k y).work ≤ (n+1)*stepWork d ∧
      (loopUse f d x n k y).live ≤ stepSpace d := by
  induction n generalizing k y with
  | zero => simp [loopUse,scalar,stepWork,stepSpace]
  | succ n ih =>
    have here := stage_cost f d x y (k+1) hf deg hx hy (by omega)
    have reduced := (remainder_spec (productSteps y.size y y 0) f hf).2
    have z : (square y f).size ≤ d := by change (remainder _ f).size ≤ _; omega
    have next := ih (k+1) _ z (by omega)
    have work : (stage f d x y (k+1)).work ≤ stepWork d := here.1.trans (Nat.le_add_right ..)
    have space : (stage f d x y (k+1)).live ≤ stepSpace d := here.2.trans (Nat.le_add_right ..)
    rw [loopUse,Nat.succ_mul]
    split
    · exact ⟨by omega,space⟩
    · simp only [seq,zero_add,max_le_iff]
      omega

/-- The candidate validator forms f, checks its degree/low bit, and computes
the initial residue. The guard and index updates have a word-scan reserve. -/
def candidateUse (d low : ℕ) :=
  let f := candidate d low
  let pre := remCost f (2:ℕ).size 2
  let bits := 16*(d+2)
  seq bits (scalar (bits+pre.bitCharge) (bits+pre.peakSlots))
    (loopUse f d (remainder 2 f) d 0 (remainder 2 f))

def perCandidate (d : ℕ) := 52*(d+2)+(d+1)*stepWork d
def perSpace (d : ℕ) := max (44*(d+2)) (stepSpace d)

theorem candidate_cost (d low : ℕ) (hd : 1<d) (small : low<2^d) (odd : low%2=1) :
    (candidateUse d low).work ≤ perCandidate d ∧ (candidateUse d low).live ≤ perSpace d := by
  let f := candidate d low
  obtain ⟨hf,deg,_,_,_⟩ := candidate_guards d low hd small odd
  change f≠0 at hf
  change f.log2=d at deg
  have size := (wordSize hf).trans (congrArg (·+1) deg)
  have r := (remainder_spec 2 f hf).2
  have lt : (remainder 2 f).size ≤ d := by omega
  have loops := loop_cost f d _ d 0 _ hf size lt lt (by omega)
  have pre := remainder_cost f (2:ℕ).size 2 (d+1) hf (by change 2 ≤ d+1; omega) size.le
  obtain ⟨_,pw,ps⟩ := pre
  change (remCost f 2 2).bitCharge ≤ 3*(12*(d+2)) at pw
  change (remCost f 2 2).peakSlots ≤ 12*(d+2) at ps
  dsimp only [candidateUse,seq,scalar,perCandidate,perSpace]
  constructor
  · change 16*(d+2)+(remCost f 2 2).bitCharge+(loopUse f d (remainder 2 f) d 0 (remainder 2 f)).work ≤ _
    omega
  · exact max_le_max (by change 16*(d+2)+(16*(d+2)+(remCost f 2 2).peakSlots) ≤ _; omega) loops.2

def searchUse (d : ℕ) : ℕ → ℕ → Usage
  | 0, _ => scalar 0 0
  | k+1, low =>
    let current := candidateUse d low
    if early (candidate d low) d then current else seq 0 current (searchUse d k (low+2))

private theorem sweep (d k low : ℕ) (hd : 1<d) (room : low+2*k ≤ 2^d+1) (odd : low%2=1) :
    (searchUse d k low).work ≤ k*perCandidate d ∧ (searchUse d k low).live ≤ perSpace d := by
  induction k generalizing low with
  | zero => simp [searchUse,scalar]
  | succ k ih =>
    have here := candidate_cost d low hd (by omega) odd
    have next := ih (low+2) (by omega) (by omega)
    rw [searchUse,Nat.succ_mul]
    split
    · exact ⟨by omega,here.2⟩
    · simp only [seq,zero_add,max_le_iff]
      omega

/-- Polynomial bit-charge and bounded live payload for the complete streamed
field selection in this register model, including rejected candidates. -/
theorem selection_cost (s : ℕ) (hs : 2 ≤ s) :
    let d := 4*(s-1).size
    let v := searchUse d (2^(d-1)) 1
    v.work ≤ (2*s)^4*perCandidate d ∧ v.live ≤ perSpace d := by
  dsimp only
  let d := 4*(s-1).size
  have hd : 1<d := by dsimp [d]; have := Nat.size_pos.mpr (show 0<s-1 by omega); omega
  have room : 2^d=2*2^(d-1) := by conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ']
  obtain ⟨work,live⟩ := sweep d (2^(d-1)) 1 hd (by omega) (by decide)
  have count := FieldSearch.candidates_bound s hs
  simp only [FieldSearch.lows,List.length_range'] at count
  exact ⟨work.trans (Nat.mul_le_mul_right _ count),live⟩

end ModeCount.FieldBudget
