import ModeCount.SparseTraversal
import ModeCount.SparseGreedyCount

namespace ModeCount.TannerClause
open Finset SourceCNF SparseTraversal SparseGreedyCount
open scoped Classical
noncomputable section
variable {n : ℕ}

def lit (i : Fin n) : ℤ := Int.ofNat (i.val+1)
def positive (n : ℕ) (C : Clause) := (univ : Finset (Fin n)).filter fun i => lit i∈C
def negative (n : ℕ) (C : Clause) := (univ : Finset (Fin n)).filter fun i => -lit i∈C

private theorem at_pos (a : Assignment n) (i : Fin n) :
    litHolds (lookup n (truth a)) (lit i) ↔ i∈a := by
  have abs : (lit i).natAbs=i.val+1 := rfl
  have pos : 0<lit i := by change (0:ℤ)<(i.val:ℤ)+1; omega
  simp [litHolds,lookup,abs,pos,truth,i.isLt]

private theorem at_neg (a : Assignment n) (i : Fin n) :
    litHolds (lookup n (truth a)) (-lit i) ↔ i∉a := by
  have abs : (-lit i).natAbs=i.val+1 := by rw [Int.natAbs_neg]; rfl
  have pos : 0<lit i := by change (0:ℤ)<(i.val:ℤ)+1; omega
  have h : ¬0< -lit i := by omega
  unfold litHolds
  rw [abs,decide_eq_false h]
  simp [lookup,truth,i.isLt]

private theorem cover (z : ℤ) (ok : DIMACSBody.legal n z) :
    ∃ i : Fin n,z=lit i ∨ z= -lit i := by
  rcases ok with ⟨nz,bound⟩
  cases z with
  | ofNat k =>
    cases k with
    | zero => simp at nz
    | succ k => exact ⟨⟨k,by exact bound⟩,Or.inl rfl⟩
  | negSucc k => exact ⟨⟨k,by exact bound⟩,Or.inr rfl⟩

private theorem clause (C : Clause) (ok : ∀ z∈C,DIMACSBody.legal n z) (a : Assignment n) :
    holds (lookup n (truth a)) C ↔
      ¬ ((∀ i∈positive n C,i∉a) ∧ (∀ i∈negative n C,i∈a)) := by
  constructor
  · rintro ⟨z,hz,sat⟩ ⟨hp,hn⟩
    obtain ⟨i,rfl|rfl⟩ := cover z (ok _ hz)
    · exact hp i (by simpa [positive] using hz) ((at_pos a i).mp sat)
    · exact (at_neg a i).mp sat (hn i (by simpa [negative] using hz))
  · contrapose!
    intro fail
    constructor
    · intro i hi inside
      exact fail ⟨lit i,(mem_filter.mp hi).2,(at_pos a i).mpr inside⟩
    · intro i hi
      by_contra outside
      exact fail ⟨-lit i,(mem_filter.mp hi).2,(at_neg a i).mpr outside⟩

def assignment (n : ℕ) : Assignment n ≃ (Fin n → Bool) where
  toFun := truth
  invFun f := univ.filter fun i => f i=true
  left_inv a := by ext; simp [truth]
  right_inv f := by funext i; cases e : f i <;> simp [truth,e]

def allRows (S : ClauseSet) : Fin S.card ≃ {C // C∈S} :=
  (Fintype.equivFinOfCardEq (by simp)).symm

theorem value (S : ClauseSet) (ok : bounded n S) :
    (univ.filter fun a : Assignment n => ∀ j : Fin S.card,
      ¬((∀ i∈(positive n (allRows S j)).sort,i∉a) ∧ (∀ i∈negative n (allRows S j),i∈a))).card =
    modelCount n S := by
  let sat := univ.filter fun a : Assignment n => ∀ j : Fin S.card,
    ¬((∀ i∈(positive n (allRows S j)).sort,i∉a) ∧ (∀ i∈negative n (allRows S j),i∈a))
  change sat.card = Nat.card {f : Fin n → Bool // setHolds (lookup n f) S}
  rw [show sat.card=Nat.card {a // a∈sat} by simp [Nat.card_eq_fintype_card]]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (assignment n)
  intro a
  simp only [sat,mem_filter,mem_univ,true_and,Finset.mem_sort]
  constructor
  · intro each C hc
    have pass := each ((allRows S).symm ⟨C,hc⟩)
    exact (clause C (ok C hc) a).mpr (by simpa using pass)
  · intro each j
    exact (clause _ (ok _ (allRows S j).property) a).mp (each _ (allRows S j).property)

end
end ModeCount.TannerClause
