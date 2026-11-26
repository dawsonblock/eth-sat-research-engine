import ModeCount.SparseMarks
import Mathlib.Data.Int.Interval

namespace ModeCount.SparseHistory
open Finset SourceCNF SparseTraversal SparseInsertions SparseMarks
open scoped Classical
noncomputable section

def layer (S : ClauseSet) (w : ℕ) := S.filter fun C => C.card=w
def added (S next : ClauseSet) (j : ℕ) := (layer (next \ S) (j+1)).card
def debt (M j : ℕ) (T : ℕ → ℕ) := ∑ i∈range j,2*M^(j-i)*T i

/-- T is indexed from zero: T j counts all insertions of width j+1. -/
inductive Path (M : ℕ) (root : ClauseSet) : List Bool → ClauseSet → ClauseSet → (ℕ → ℕ) → Prop where
  | start : Path M root [] root ∅ (fun _ => 0)
  | take {ds S old T c H} (prev : Path M root ds S old T) (step : pick S M=some (c,H)) (b : Bool) :
      Path M root (b::ds) (child S c H b) (marks old S (child S c H b))
        (fun i => T i+added S (child S c H b) i)

theorem state {M n k : ℕ} {root S old : ClauseSet} {ds T} (p : Path M root ds S old T)
    (hm : 2≤M) (red : Reduced root) (legal : bounded n root) (small : width k root) :
    Reduced S ∧ bounded n S ∧ width k S ∧ old⊆S ∧ Degree M old := by
  induction p with
  | start =>
    refine ⟨red,legal,small,empty_subset _,?_⟩
    intro U j _ _
    simp [selected,Nat.pow_pos (by omega : 0<M)]
  | @take ds S old T c H prev step b ih =>
    obtain ⟨rs,ls,ws,sub,d⟩ := ih
    have v := picked hm step
    have l := child_bounds ls v
    have w := children_width ws v
    have good := preserve hm rs step sub d b
    refine ⟨?_,?_,?_,union_subset inter_subset_right sdiff_subset,good⟩
    · cases b <;> exact normalized _
    · cases b; exact l.1; exact l.2
    · cases b; exact w.1; exact w.2

private theorem new_pos {M c : ℕ} {H : Clause} {S : ClauseSet}
    (hm : 2≤M) (red : Reduced S) (step : pick S M=some (c,H)) (b : Bool) :
    ∀ Q∈child S c H b \ S, 0<Q.card := by
  obtain ⟨a,r,_,sizes,_⟩ := split_changes red step hm
  have v := picked hm step
  cases b
  · change ∀ Q∈splitA S c H \ S,_
    rw [a]; simpa using v.nonempty
  · change ∀ Q∈splitB S c H \ S,_
    rw [r]; intro Q h
    rcases mem_union.mp h with pet|u
    · have := sizes _ pet; have := v.proper; omega
    · obtain ⟨_,_,rfl⟩ := mem_image.mp (mem_sdiff.mp u).1; simp

/-- Cover deleted marked clauses with the incidences of the fresh strict
subsets. Overlap only increases the upper bound. -/
theorem charge {S next old : ClauseSet} (M j : ℕ) (sub : old⊆S) (good : Degree M old)
    (fresh : ∀ Q∈next \ S,0<Q.card)
    (cover : ∀ C∈S \ next,∃ D∈next \ S,D ⊂ C) :
    (layer (old \ next) (j+1)).card≤debt M j (added S next) := by
  let group := fun i => layer (next \ S) (i+1)
  let victims := fun (i : ℕ) => (group i).biUnion (selected old (j+1))
  have all : layer (old \ next) (j+1) ⊆ (range j).biUnion victims := by
    intro C hc
    obtain ⟨gone,wd⟩ := mem_filter.mp hc
    obtain ⟨was,absent⟩ := mem_sdiff.mp gone
    obtain ⟨D,hd,lt⟩ := cover _ (mem_sdiff.mpr ⟨sub was,absent⟩)
    have less := card_lt_card lt
    have pos := fresh _ hd
    refine mem_biUnion.mpr ⟨D.card-1,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨D,mem_filter.mpr ⟨hd,by omega⟩,mem_filter.mpr ⟨was,wd,lt.le⟩⟩⟩
  refine (card_le_card all).trans (card_biUnion_le.trans (sum_le_sum fun i hi => ?_))
  have each (D) (hd : D∈group i) : (selected old (j+1) D).card≤2*M^(j-i) := by
    have eq := (mem_filter.mp hd).2
    have lt := mem_range.mp hi
    simpa [eq] using (good D (j+1) (by omega) (by omega)).le
  simpa [added,group,Nat.mul_comm] using
    (card_biUnion_le (s:=group i) (t:=selected old (j+1))).trans (sum_le_sum each)

private theorem balance (S next old : ClauseSet) (j : ℕ) (sub : old⊆S) :
    (layer old (j+1)).card+added S next j =
    (layer (marks old S next) (j+1)).card + (layer (old \ next) (j+1)).card := by
  let w := j+1
  have dis : Disjoint (layer (old∩next) w) (layer (next \ S) w) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp b).1).2 (sub (mem_inter.mp (mem_filter.mp a).1).1)
  have e : layer (marks old S next) w = layer (old∩next) w ∪ layer (next \ S) w := filter_union ..
  have keep : layer (old∩next) w = layer old w ∩ next := by ext; simp [layer,and_assoc,and_comm,and_left_comm]
  have gone : layer (old \ next) w = layer old w \ next := by ext; simp [layer,and_assoc,and_comm,and_left_comm]
  have part := card_sdiff_add_card_inter (layer old w) next
  change (layer old w).card+(layer (next \ S) w).card=_
  change _=(layer (marks old S next) w).card+(layer (old \ next) w).card
  rw [e,card_union_of_disjoint dis,keep,gone]; omega

theorem ledger {M n k : ℕ} {root S old : ClauseSet} {ds T} (p : Path M root ds S old T)
    (hm : 2≤M) (red : Reduced root) (legal : bounded n root) (small : width k root) :
    ∀ j,T j ≤ (layer old (j+1)).card+debt M j T := by
  induction p with
  | start => simp
  | @take ds S old T c H prev step b ih =>
    let next := child S c H b
    obtain ⟨rs,_,_,sub,good⟩ := state prev hm red legal small
    have ch := (split_changes rs step hm).2.2.2.2
    have mem : next∈[splitA S c H,splitB S c H] := by cases b <;> simp [next,child]
    intro j
    have lost := charge M j sub good (new_pos hm rs step b) (ch _ mem)
    have bal := balance S next old j sub
    have acc := ih j
    change T j+added S next j ≤ (layer (marks old S next) (j+1)).card+_
    have d : debt M j (fun i => T i + added S next i)=debt M j T+debt M j (added S next) := by
      simp [debt,Nat.mul_add,sum_add_distrib]
    rw [d]
    dsimp only [next] at *
    omega

private def alphabet (n : ℕ) := (Icc (-(n:ℤ)) (n:ℤ)).erase 0

private theorem live_bound {M n : ℕ} {old S : ClauseSet} (legal : bounded n S)
    (hm : 2≤M) (sub : old⊆S) (good : Degree M old) (j : ℕ) :
    (layer old (j+1)).card≤4*n*M^j := by
  have len : (alphabet n).card=2*n := by
    rw [alphabet,card_erase_of_mem (by simp),Int.card_Icc]; omega
  have cover : layer old (j+1)⊆(alphabet n).biUnion (fun z => selected old (j+1) {z}) := by
    intro C hc
    obtain ⟨was,width⟩ := mem_filter.mp hc
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<C.card by omega)
    obtain ⟨nz,bound⟩ := legal C (sub was) z hz
    have mem : z∈alphabet n := by
      apply mem_erase.mpr; refine ⟨nz,mem_Icc.mpr ?_⟩
      cases z <;> simp_all <;> omega
    exact mem_biUnion.mpr ⟨z,mem,mem_filter.mpr ⟨was,width,singleton_subset_iff.mpr hz⟩⟩
  have each (z : ℤ) : (selected old (j+1) {z}).card ≤ 2*M^j := by
    cases j with
    | zero =>
      have s : selected old 1 {z} ⊆ ({{z}} : ClauseSet) := by
        intro Q h
        obtain ⟨_,size,inc⟩ := mem_filter.mp h
        exact mem_singleton.mpr (eq_of_subset_of_card_le inc (by simp [size])).symm
      simpa using (card_le_card s).trans (by simp : ({{z}} : ClauseSet).card≤2)
    | succ j => simpa using (good {z} (j+1+1) (by simp) (by simp)).le
  calc
    _ ≤ ∑ z∈alphabet n,(selected old (j+1) {z}).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _∈alphabet n,2*M^j := sum_le_sum fun z _ => each z
    _ = _ := by simp [len]; ring

/-- Cumulative insertions, including marks deleted arbitrarily far down the path. -/
theorem total_insertions {M n k : ℕ} {root S old : ClauseSet} {ds T} (p : Path M root ds S old T)
    (hm : 2≤M) (red : Reduced root) (legal : bounded n root) (small : width k root) :
    ∀ j,T j≤4*(3*M)^j*n := by
  obtain ⟨_,valid,_,sub,good⟩ := state p hm red legal small
  have recurrence (j : ℕ) : T j≤4*n*M^j+debt M j T := (ledger p hm red legal small j).trans (Nat.add_le_add_right (live_bound valid hm sub good j) _)
  have geom (j : ℕ) : 1+2*(∑ i∈range j,3^i)=3^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ]; omega
  intro j; induction j using Nat.strong_induction_on with
  | h j ih =>
    apply (recurrence j).trans
    have each (i : ℕ) (hi : i∈range j) : 2*M^(j-i)*T i ≤ (4*n*M^j)*(2*3^i) := calc
      _ ≤ 2*M^(j-i)*(4*(3*M)^i*n) := Nat.mul_le_mul_left _ (ih i (mem_range.mp hi))
      _ = _ := by
        rw [mul_pow]
        calc
          _ = (4*n)*(2*3^i)*(M^(j-i)*M^i) := by ring
          _ = _ := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hi).le]; ring
    have bound := sum_le_sum each
    change debt M j T ≤ _ at bound
    apply (Nat.add_le_add_left bound _).trans_eq
    rw [←mul_sum,←mul_sum, mul_pow, ←geom j]; ring

end
end ModeCount.SparseHistory
