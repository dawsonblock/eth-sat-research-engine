import ModeCount.CNFChain
import ModeCount.DIMACSBody
import ModeCount.SourceCNFNormalize

namespace ModeCount.CNFPositions
open CNFChain SourceCNF Finset
open scoped Classical
noncomputable section

variable (rows : List (List ℤ))
abbrev Position := (r : Fin rows.length) × Fin (rows.get r).length

def literal (o : Position rows) := (rows.get o.1).get o.2
def ordered := (List.finRange rows.length).flatMap fun r =>
  (List.finRange (rows.get r).length).map (fun i => (⟨r,i⟩ : Position rows))

theorem covers (o : Position rows) : o ∈ ordered rows := by
  obtain ⟨r,i⟩ := o
  exact List.mem_flatMap.mpr ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

def occurrences {n : ℕ} (v : Fin n) :=
  (ordered rows).filter fun o => (literal rows o).natAbs = v.val+1
def uses {n : ℕ} (v : Fin n) := (occurrences rows v).length
def location {n : ℕ} (o : Port (@uses rows n)) := (occurrences rows o.1).get o.2
def owner {n : ℕ} (o : Port (@uses rows n)) := (location rows o).1
def sign {n : ℕ} (o : Port (@uses rows n)) := decide (0 < literal rows (location rows o))

private theorem named {n : ℕ} (o : Port (@uses rows n)) :
    (literal rows (location rows o)).natAbs=o.1.val+1 :=
  of_decide_eq_true (List.mem_filter.mp ((occurrences rows o.1).get_mem o.2)).2

private theorem locate {n : ℕ} (ok : DIMACSBody.valid n rows) (q : Position rows) :
    ∃ o : Port (@uses rows n), location rows o=q := by
  let z := literal rows q
  have hz := ok _ (rows.get_mem q.1) z ((rows.get q.1).get_mem q.2)
  have nz : 0<z.natAbs := Int.natAbs_pos.mpr hz.1
  have lim := hz.2
  let v : Fin n := ⟨z.natAbs-1,by omega⟩
  have mem : q ∈ occurrences rows v := List.mem_filter.mpr ⟨covers rows q,by
    apply decide_eq_true
    change z.natAbs=z.natAbs-1+1
    omega⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  exact ⟨⟨v,i⟩,hi⟩

private theorem ordered_nodup : (ordered rows).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro r _
    exact (List.nodup_finRange _).map (fun i j eq => by cases eq; rfl)
  · apply (List.nodup_finRange _).imp
    intro r s ne q h₁ h₂
    obtain ⟨i,_,eq₁⟩ := List.mem_map.mp h₁
    obtain ⟨j,_,eq₂⟩ := List.mem_map.mp h₂
    exact ne (congrArg Sigma.fst (eq₁.trans eq₂.symm))

/-- An emitted literal position has one variable and one index in that
variable's occurrence list, even when two literal values coincide. -/
def occurrenceEquiv {n : ℕ} (ok : DIMACSBody.valid n rows) :
    Port (@uses rows n) ≃ Position rows := Equiv.ofBijective (location rows) (by
  constructor
  · rintro ⟨v,i⟩ ⟨w,j⟩ eq
    have h := (named rows ⟨v,i⟩).symm.trans
      ((congrArg (fun q => (literal rows q).natAbs) eq).trans (named rows ⟨w,j⟩))
    obtain rfl : v=w := Fin.ext (Nat.add_right_cancel h)
    have nd : (occurrences rows v).Nodup := (ordered_nodup rows).filter _
    obtain rfl : i=j := nd.get_inj_iff.mp eq
    rfl
  · exact locate rows ok)

theorem wire_bound {n : ℕ} (ok : DIMACSBody.valid n rows) (k : ℕ)
    (width : ∀ r : Fin rows.length, (rows.get r).length ≤ k) :
    Fintype.card (Wire (@uses rows n)) ≤ 4 * k * rows.length := by
  let freq := @uses rows n
  have ports : Fintype.card (Port freq) = ∑ r : Fin rows.length, (rows.get r).length := by
    rw [Fintype.card_congr (occurrenceEquiv rows ok)]
    simp [Position,Fintype.card_sigma]
  have bound : Fintype.card (Port freq) ≤ rows.length*k := by
    rw [ports]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun r _ => width r)
  have bridges : Fintype.card (Bridge freq) ≤ Fintype.card (Port freq) := by
    simp only [Bridge,Port,Fintype.card_sigma,Fintype.card_fin]
    apply Finset.sum_le_sum
    intro v _
    simp only [nodes]
    split <;> omega
  change Fintype.card ((Port freq ⊕ Bridge freq) × Bool) ≤ _
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool]
  rw [Nat.mul_comm rows.length k] at bound
  rw [Nat.mul_assoc]
  omega

theorem satisfies_iff {n : ℕ} (ok : DIMACSBody.valid n rows) (x : Fin n → Bool) :
    satisfies (@uses rows n) (owner rows) (sign rows) x ↔ rawHolds (lookup n x) rows := by
  have bit (o : Port (@uses rows n)) : litHolds (lookup n x) (literal rows (location rows o)) ↔
      x o.1=sign rows o := by
    simp [litHolds,lookup,named rows o,o.1.isLt,sign]
  constructor
  · intro h c hc
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨o,atRow,sat⟩ := h r
    refine ⟨literal rows (location rows o),?_,(bit o).mpr sat⟩
    change (location rows o).1 = r at atRow
    rw [←atRow]
    exact (rows.get _).get_mem _
  · intro h r
    obtain ⟨z,hz,sat⟩ := h _ (rows.get_mem r)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    obtain ⟨o,atPort⟩ := locate rows ok ⟨r,i⟩
    refine ⟨o,congrArg Sigma.fst atPort,(bit o).mp ?_⟩
    rw [atPort]
    simpa only [literal,hi] using sat

/-- The two Python sorts do not affect satisfaction. This representation uses
the same increasing (absolute value, signed value) and clause lexicographic order. -/
def canonical (raw : List (List ℤ)) :=
  ((normalizeFrom raw ∅).toList.map (fun c =>
    c.toList.mergeSort (fun x y => decide ((x.natAbs < y.natAbs) ∨
      (x.natAbs = y.natAbs ∧ x ≤ y))))).mergeSort

private theorem normalized_valid (n : ℕ) (raw : List (List ℤ)) (ok : DIMACSBody.valid n raw)
    (acc : Finset (Finset ℤ)) (prev : ∀ c∈acc, ∀ z∈c, DIMACSBody.legal n z) :
    ∀ c∈normalizeFrom raw acc, ∀ z∈c, DIMACSBody.legal n z := by
  induction raw generalizing acc with
  | nil => exact prev
  | cons row tail ih =>
    have rest : DIMACSBody.valid n tail := fun c hc => ok c (by simp [hc])
    dsimp only [normalizeFrom]
    split
    · exact ih rest acc prev
    · split
      · simp
      · apply ih rest
        intro c hc z hz
        rcases mem_insert.mp hc with rfl | old
        · exact ok row (by simp) z (List.mem_toFinset.mp hz)
        · exact prev c old z hz

private theorem member_canonical (c : List ℤ) :
    c∈canonical rows → c.toFinset∈normalizeFrom rows ∅ := by
  intro hc
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hc)
  rw [List.toFinset_eq_of_perm _ _ (List.mergeSort_perm _ _)]
  simpa using hs

theorem canonical_valid {n : ℕ} (ok : DIMACSBody.valid n rows) :
    DIMACSBody.valid n (canonical rows) := by
  intro c hc z hz
  exact normalized_valid n rows ok ∅ (by simp) _ (member_canonical rows c hc) z (List.mem_toFinset.mpr hz)

theorem canonical_iff {n : ℕ} (ok : DIMACSBody.valid n rows) (x : Fin n → Bool) :
    rawHolds (lookup n x) (canonical rows) ↔ rawHolds (lookup n x) rows := by
  have equiv : rawHolds (lookup n x) (canonical rows) ↔ setHolds (lookup n x) (normalizeFrom rows ∅) := by
    unfold rawHolds setHolds canonical
    simp
  rw [equiv,normalizeFrom_correct _ _ (fun c hc z hz => (ok c hc z hz).1)]
  simp [setHolds]

end
end ModeCount.CNFPositions
