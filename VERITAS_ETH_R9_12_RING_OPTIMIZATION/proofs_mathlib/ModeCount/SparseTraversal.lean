import ModeCount.SparseParameter
import ModeCount.FixedDensityProgram
import ModeCount.SourceSparseSplit

namespace ModeCount.SparseTraversal
open Finset SourceCNF
open scoped Classical
noncomputable section

def mass (S : ClauseSet) := ∑ c ∈ S, c.card

private theorem mono {S T : ClauseSet} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset h

private theorem norm_sub (S : ClauseSet) : antichain S ⊆ S :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

private theorem union_mass (S T : ClauseSet) : mass (S ∪ T) ≤ mass S + mass T := by
  have eq := sum_union_inter (s₁ := S) (s₂ := T) (f := fun c : Clause => c.card)
  unfold mass
  omega

private theorem image_mass {I : Type} (s : Finset I) (f : I → Clause) :
    mass (s.image f) ≤ ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [image_insert, sum_insert hi]
    by_cases h : f i ∈ s.image f
    · rw [insert_eq_of_mem h]; omega
    · simpa [mass,sum_insert h] using Nat.add_le_add_left ih (f i).card

structure Violation (S : ClauseSet) (c : ℕ) (H : Clause) : Prop where
  nonempty : 0 < H.card
  proper : H.card < c
  multiple : 2 ≤ (selected S c H).card

theorem decreases (S : ClauseSet) (c : ℕ) (H : Clause) (v : Violation S c H) :
    mass (splitA S c H) < mass S ∧ mass (splitB S c H) < mass S := by
  let p := selected S c H
  let g := S \ p
  have split : mass g + p.card*c = mass S := by
    have sub : p ⊆ S := filter_subset ..
    have eq := sum_sdiff (f := fun t : Clause => t.card) sub
    have equal : mass p = p.card*c := by
      unfold mass
      rw [sum_congr rfl (fun i hi => (mem_filter.mp (show i∈selected S c H from hi)).2.1)]
      simp [p]
    change mass g + p.card*c = mass S
    rw [←equal]; exact eq
  have a : mass (splitA S c H) ≤ H.card + mass g := by
    apply (mono (norm_sub _)).trans
    have := union_mass {H} g
    simpa [mass] using this
  have petals : mass (p.image (fun t => t \ H)) ≤ p.card*(c-H.card) := by
    apply (image_mass _ _).trans
    apply le_of_eq
    rw [sum_congr rfl (fun t ht => by
      obtain ⟨eq,sub⟩ := (mem_filter.mp (show t∈selected S c H from ht)).2
      exact (card_sdiff_of_subset sub).trans (congrArg (· - H.card) eq))]
    simp
  have units : mass (H.image (fun z => {-z})) ≤ H.card := by
    simpa using image_mass H (fun z => {-z})
  have b : mass (splitB S c H) ≤ mass g + p.card*(c-H.card) + H.card := by
    exact (mono (norm_sub _)).trans ((union_mass _ _).trans (Nat.add_le_add
      ((union_mass _ _).trans (Nat.add_le_add_left petals _)) units))
  have gap : H.card < p.card*H.card := by
    have two : 2 ≤ p.card := v.multiple
    have := Nat.mul_le_mul_right H.card two
    have := v.nonempty
    omega
  have mult := Nat.mul_add p.card (c-H.card) H.card
  rw [Nat.sub_add_cancel v.proper.le] at mult
  omega

def candidates (S : ClauseSet) (M : ℕ) : Finset (ℕ × Clause) :=
  (S.biUnion fun C => C.powerset.image (fun H => (C.card,H))).filter fun (c,H) =>
    0 < H.card ∧ H.card < c ∧ M^(c-H.card) ≤ (selected S c H).card

private theorem candidate_iff (S : ClauseSet) (M c : ℕ) (H : Clause) (hm : 2≤M) :
    (c,H)∈candidates S M ↔
      0<H.card ∧ H.card<c ∧ M^(c-H.card)≤(selected S c H).card := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨?_,h⟩
    have pos : 0<(selected S c H).card := (Nat.pow_pos (by omega : 0<M)).trans_le h.2.2
    obtain ⟨C,hC⟩ := card_pos.mp pos
    obtain ⟨hc,eq,sub⟩ := mem_filter.mp hC
    exact mem_biUnion.mpr ⟨C,hc,mem_image.mpr ⟨H,mem_powerset.mpr sub,by simp [eq]⟩⟩

def priority (p : ℕ × Clause) : List ℤ :=
  (p.1 : ℤ) :: ((p.1-p.2.card : ℕ) : ℤ) :: p.2.sort

def pick (S : ClauseSet) (M : ℕ) :=
  ((candidates S M).toList.mergeSort (fun p q => decide (priority p ≤ priority q))).head?

theorem picked {S : ClauseSet} {M c : ℕ} {H : Clause} (hm : 2≤M)
    (ok : pick S M = some (c,H)) : Violation S c H := by
  have mem := List.mem_of_mem_head? (show (c,H)∈_ from ok)
  have h : (c,H) ∈ candidates S M := by simpa using mem
  obtain ⟨pos,proper,threshold⟩ := (candidate_iff S M c H hm).mp h
  refine ⟨pos,proper,?_⟩
  exact (hm.trans (Nat.le_self_pow (by omega : c-H.card≠0) M)).trans threshold


/-- Legal DIMACS variables at the original declared size, including unused ones. -/
def bounded (n : ℕ) (S : ClauseSet) := ∀ c∈S, ∀ z∈c, DIMACSBody.legal n z

private theorem core_bounded {n c : ℕ} {S : ClauseSet} {H : Clause}
    (ok : bounded n S) (v : Violation S c H) : ∀ z∈H, DIMACSBody.legal n z := by
  have hn : 0<(selected S c H).card := by have := v.multiple; omega
  obtain ⟨C,hC⟩ := card_pos.mp hn
  obtain ⟨hc,_,sub⟩ := mem_filter.mp hC
  exact fun z hz => ok C hc z (sub hz)

private theorem child_bounds {n c : ℕ} {S : ClauseSet} {H : Clause}
    (ok : bounded n S) (v : Violation S c H) :
    bounded n (splitA S c H) ∧ bounded n (splitB S c H) := by
  have core := core_bounded ok v
  constructor
  · intro C hc
    rcases mem_insert.mp (norm_sub _ hc) with rfl|hg
    · exact core
    · exact ok C (mem_sdiff.mp hg).1
  · intro C hc z hz
    rcases mem_union.mp (norm_sub _ hc) with h|h
    · rcases mem_union.mp h with hg|hp
      · exact ok C (mem_sdiff.mp hg).1 z hz
      · obtain ⟨D,hd,rfl⟩ := mem_image.mp hp
        exact ok D (mem_filter.mp hd).1 z (mem_sdiff.mp hz).1
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain rfl := mem_singleton.mp hz
      simpa [DIMACSBody.legal] using core t ht

def rows (S : ClauseSet) : List (List ℤ) := S.toList.map fun c => c.sort

private theorem rows_valid {S : ClauseSet} {n : ℕ} (ok : bounded n S) :
    DIMACSBody.valid n (rows S) := by
  intro c hc z hz
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hc
  exact ok C (mem_toList.mp hC) z (by simpa using hz)

def leaf (n : ℕ) (S : ClauseSet) :=
  if h : DIMACSBody.valid n (rows S) then
    FixedDensityProgram.count (rows S) h
      (FieldControl.field (CNFOrdered.size n (CNFPositions.canonical (rows S))) (Nat.le_max_left ..))
  else 0

theorem leaf_count {n : ℕ} {S : ClauseSet} (ok : bounded n S) :
    leaf n S=modelCount n S := by
  rw [leaf,dite_eq_left (rows_valid ok),FixedDensityProgram.count_correct]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  simp [rows,rawHolds,setHolds]

/-- This measure justifies stack recursion. It is erased and never constructed by Python. -/
def potential (stack : List ClauseSet) := (stack.map (fun S => 3^mass S)).sum

private theorem pop_smaller (S : ClauseSet) (tail : List ClauseSet) :
    potential tail < potential (S::tail) := by
  simp [potential]

private theorem push_smaller {S : ClauseSet} {c : ℕ} {H : Clause} (v : Violation S c H)
    (tail : List ClauseSet) :
    potential (splitB S c H::splitA S c H::tail) < potential (S::tail) := by
  obtain ⟨a,b⟩ := decreases S c H v
  have scaled {i : ℕ} (h : i < mass S) : 3*3^i ≤ 3^mass S := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  have := scaled a
  have := scaled b
  have pos : 0 < 3^mass S := by positivity
  simp only [potential,List.map_cons,List.sum_cons]
  omega

def walk (value : ClauseSet → ℕ) (M : ℕ) (hm : 2≤M) (stack : List ClauseSet) : ℕ :=
  match stack with
  | [] => 0
  | S::tail => match _eq : pick S M with
    | none => value S + walk value M hm tail
    | some (c,H) => walk value M hm (splitB S c H::splitA S c H::tail)
termination_by potential stack
decreasing_by
  · exact pop_smaller ..
  · exact push_smaller (picked hm _eq) _

theorem walk_count (n M : ℕ) (hm : 2≤M) (stack : List ClauseSet)
    (value : ClauseSet → ℕ) (leaf_ok : ∀ S, bounded n S → pick S M=none → value S=modelCount n S)
    (valid : ∀ S∈stack,bounded n S) :
    walk value M hm stack = (stack.map (modelCount n)).sum := by
  induction stack using (walk.induct M hm) with
  | case1 => rw [walk]; rfl
  | case2 S tail eq ih =>
    rw [walk]
    split
    · rw [leaf_ok S (valid S (by simp)) eq, ih (fun T ht => valid T (by simp [ht]))]; rfl
    · grind
  | case3 S tail c H eq ih =>
    have ok := valid S (by simp)
    have v := picked hm eq
    obtain ⟨ba,bb⟩ := child_bounds ok v
    have core := core_bounded ok v
    rw [walk]
    split
    · grind
    · rename_i c' H' branch
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (branch.symm.trans eq))
      rw [ih]
      · simp only [List.map_cons,List.sum_cons]
        rw [split_count S n c' H' (fun C h z hz => (ok C h z hz).1) (fun z hz => (core z hz).1)]
        omega
      · intro T ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact bb
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ba
        exact valid T (by simp [ht])


/-- The head of the list is the top of the Python stack. A suspended left
sibling takes up one slot while its right sibling is processed. -/
def fits (R : ℕ) : List ClauseSet → Prop
  | [] => True
  | S::ss => mass S + ss.length ≤ R ∧ fits R ss

inductive Steps (M : ℕ) (root : ClauseSet) : ℕ → List ClauseSet → Prop where
  | initial : Steps M root 0 [root]
  | pop {steps S ss} : Steps M root steps (S::ss) → pick S M=none →
      Steps M root (steps+1) ss
  | push {steps S ss c H} : Steps M root steps (S::ss) → pick S M=some (c,H) →
      Steps M root (steps+1) (splitB S c H::splitA S c H::ss)

def Reach (M : ℕ) (root : ClauseSet) (ss : List ClauseSet) := ∃ i, Steps M root i ss

theorem stack_fits {M : ℕ} (hm : 2≤M) {root : ClauseSet} {ss : List ClauseSet}
    (reachable : Reach M root ss) : fits (mass root) ss := by
  obtain ⟨_,run⟩ := reachable
  induction run with
  | initial => simp [fits]
  | pop _ _ ih => exact ih.2
  | push _ eq ih =>
    obtain ⟨a,b⟩ := decreases _ _ _ (picked hm eq)
    obtain ⟨head,tail⟩ := ih
    simp only [fits,List.length_cons]
    exact ⟨by omega,by omega,tail⟩

theorem stack_space {M : ℕ} (hm : 2≤M) {root : ClauseSet} {ss : List ClauseSet}
    (reachable : Reach M root ss) :
    ss.length ≤ mass root+1 ∧ (ss.map mass).sum ≤ (mass root+1)*mass root := by
  have fit := stack_fits hm reachable
  have sum_bound (s : List ClauseSet) (f : fits (mass root) s) :
      (s.map mass).sum ≤ s.length * mass root := by
    induction s with
    | nil => simp
    | cons x xs ih =>
      have ⟨a,b⟩ := f
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := ih b
      omega
  have length : ss.length ≤ mass root+1 := by
    cases ss with
    | nil => simp
    | cons x xs => have := fit.1; simp only [List.length_cons]; omega
  exact ⟨length,(sum_bound ss fit).trans (Nat.mul_le_mul_right _ length)⟩

def initial (raw : List (List ℤ)) := (raw.map List.toFinset).toFinset

def count (n M : ℕ) (hm : 2≤M) (raw : List (List ℤ)) :=
  walk (leaf n) M hm [antichain (initial raw)]

theorem exact_count (n M : ℕ) (hm : 2≤M) (raw : List (List ℤ)) (valid : DIMACSBody.valid n raw) :
    count n M hm raw = Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} := by
  let S := initial raw
  have ok : bounded n S := by
    intro C hc z hz
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact valid row hr z (List.mem_toFinset.mp hz)
  rw [count,walk_count n M hm _ _ (fun _ h _ => leaf_count h)]
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,modelCount]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    rw [antichain_correct _ (fun C hc z hz => (ok C hc z hz).1)]
    simp [S,initial,setHolds,rawHolds]
  · intro T ht
    obtain rfl := List.mem_singleton.mp ht
    exact fun C hc => ok C (norm_sub _ hc)


private theorem none_iff (S : ClauseSet) (M : ℕ) :
    pick S M=none ↔ candidates S M=∅ := by
  unfold pick
  rw [List.head?_eq_none_iff,←List.length_eq_zero_iff]
  simp

theorem terminal_degree {S : ClauseSet} {M : ℕ} (hm : 2≤M) (stop : pick S M=none)
    (z : ℤ) (j : ℕ) : (selected S (j+1) {z}).card ≤ M^j := by
  cases j with
  | zero =>
    simp only [zero_add,pow_zero]
    apply (card_le_card (t := ({{z}} : ClauseSet)) _).trans_eq (card_singleton _)
    intro C hc
    obtain ⟨_,size,sub⟩ := mem_filter.mp hc
    exact mem_singleton.mpr (eq_of_subset_of_card_le sub (by simpa using size.le)).symm
  | succ j =>
    by_contra! tooMany
    have mem : (j+1+1,{z}) ∈ candidates S M := (candidate_iff _ _ _ _ hm).mpr (by
      simp only [card_singleton]
      exact ⟨by decide,by omega,by simpa using tooMany.le⟩)
    rw [(none_iff _ _).mp stop] at mem
    exact notMem_empty _ mem

def width (k : ℕ) (S : ClauseSet) := ∀ C∈S,C.card≤k

theorem terminal_occurrences {S : ClauseSet} {M k : ℕ} (hm : 2≤M)
    (stop : pick S M=none) (small : width k S) (z : ℤ) :
    (S.filter (fun C => z∈C)).card ≤ ∑ j ∈ range k,M^j := by
  let hits := S.filter fun C => z∈C
  have valid (C : Clause) (hc : C∈hits) : C.card-1<k := by
    have ⟨hS,hz⟩ := mem_filter.mp hc
    have := small C hS
    have := card_pos.mpr (show C.Nonempty from ⟨z,hz⟩)
    omega
  have partition := sum_card_fiberwise_eq_card_filter hits (range k) (fun C => C.card-1)
  rw [filter_eq_self.mpr (fun C h => mem_range.mpr (valid C h))] at partition
  change hits.card ≤ _
  rw [←partition]
  apply sum_le_sum
  intro j _
  apply (card_le_card (t:=selected S (j+1) {z}) _).trans (terminal_degree hm stop z j)
  intro C hc
  obtain ⟨hh,eq⟩ := mem_filter.mp hc
  obtain ⟨hC,hz⟩ := mem_filter.mp hh
  have := card_pos.mpr (show C.Nonempty from ⟨z,hz⟩)
  exact mem_filter.mpr ⟨hC,by omega,singleton_subset_iff.mpr hz⟩

theorem terminal_variable {S : ClauseSet} {M k : ℕ} (hm : 2≤M)
    (stop : pick S M=none) (small : width k S) (z : ℤ) :
    (S.filter (fun C => z∈C)).card + (S.filter (fun C => -z∈C)).card ≤
      2*∑ j ∈ range k,M^j := by
  rw [two_mul]
  exact Nat.add_le_add (terminal_occurrences hm stop small z) (terminal_occurrences hm stop small (-z))


private theorem children_width {k c : ℕ} {S : ClauseSet} {H : Clause}
    (small : width k S) (v : Violation S c H) :
    width k (splitA S c H) ∧ width k (splitB S c H) := by
  have hn : 0<(selected S c H).card := by have := v.multiple; omega
  obtain ⟨C,hC⟩ := card_pos.mp hn
  obtain ⟨hc,eq,_⟩ := mem_filter.mp hC
  have limit : c ≤ k := eq ▸ small C hc
  constructor
  · intro T ht
    rcases mem_insert.mp (norm_sub _ ht) with rfl|hg
    · exact v.proper.le.trans limit
    · exact small _ (mem_sdiff.mp hg).1
  · intro T ht
    rcases mem_union.mp (norm_sub _ ht) with h|h
    · rcases mem_union.mp h with hg|hp
      · exact small _ (mem_sdiff.mp hg).1
      · obtain ⟨D,hd,rfl⟩ := mem_image.mp hp
        exact (card_le_card sdiff_subset).trans (small _ (mem_filter.mp hd).1)
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      simp only [card_singleton]
      have := v.proper
      omega

theorem reachable_width {M k : ℕ} (hm : 2≤M) {root : ClauseSet} {ss : List ClauseSet}
    (small : width k root) (reachable : Reach M root ss) : ∀ S∈ss,width k S := by
  obtain ⟨_,run⟩ := reachable
  induction run with
  | initial => simpa
  | pop _ _ ih => exact fun S h => ih S (List.mem_cons_of_mem _ h)
  | push _ eq ih =>
    have ⟨a,b⟩ := children_width (ih _ (List.mem_cons_self ..)) (picked hm eq)
    intro S hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact b
    rcases List.mem_cons.mp hs with rfl|hs
    · exact a
    exact ih S (List.mem_cons_of_mem _ hs)

theorem reachable_bounded {M n : ℕ} (hm : 2≤M) {root : ClauseSet} {ss : List ClauseSet}
    (valid : bounded n root) (reachable : Reach M root ss) : ∀ S∈ss,bounded n S := by
  obtain ⟨_,run⟩ := reachable
  induction run with
  | initial => simpa
  | pop _ _ ih => exact fun S h => ih S (List.mem_cons_of_mem _ h)
  | push _ eq ih =>
    obtain ⟨a,b⟩ := child_bounds (ih _ (List.mem_cons_self ..)) (picked hm eq)
    intro S hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact b
    rcases List.mem_cons.mp hs with rfl|hs
    · exact a
    exact ih S (List.mem_cons_of_mem _ hs)

theorem emitted_variable_bound {M k : ℕ} (hm : 2≤M) {root S : ClauseSet} {ss : List ClauseSet}
    (small : width k root) (reachable : Reach M root (S::ss)) (stop : pick S M=none) (z : ℤ) :
    (S.filter (fun C => z∈C)).card + (S.filter (fun C => -z∈C)).card ≤
      2*∑ j ∈ range k,M^j :=
  terminal_variable hm stop (reachable_width hm small reachable _ (List.mem_cons_self ..)) z

/-- Each source iteration consumes at least one unit of the same termination
measure. This bounds the width of its node counter even on a long traversal. -/
theorem node_counter {M steps : ℕ} (hm : 2≤M) {root : ClauseSet} {ss : List ClauseSet}
    (run : Steps M root steps ss) : steps+potential ss ≤ 3^mass root := by
  induction run with
  | initial => simp [potential]
  | @pop steps S ss _ _ ih =>
    have := pop_smaller S ss
    omega
  | @push steps S ss c H _ eq ih =>
    have := push_smaller (picked hm eq) ss
    omega


theorem picked_priority {S : ClauseSet} {M : ℕ} {p q : ℕ × Clause}
    (chosen : pick S M=some p) (eligible : q∈candidates S M) : priority p ≤ priority q := by
  let le := fun (a b : ℕ × Clause) => decide (priority a ≤ priority b)
  let sorted := (candidates S M).toList.mergeSort le
  have trans : ∀ a b c,le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have total : ∀ a b,le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun a b => le_total _ _
  have pairs := List.pairwise_mergeSort trans total (candidates S M).toList
  have hq : q∈sorted := by simpa [sorted] using eligible
  change sorted.head?=some p at chosen
  change sorted.Pairwise (fun a b => le a b = true) at pairs
  cases h : sorted with
  | nil => simp [h] at chosen
  | cons x xs =>
    rw [h] at pairs hq chosen
    obtain rfl : x=p := by simpa using chosen
    rcases List.mem_cons.mp hq with rfl|tail
    · exact le_refl _
    · exact of_decide_eq_true ((List.pairwise_cons.mp pairs).1 q tail)

theorem input_mass (raw : List (List ℤ)) :
    mass (antichain (initial raw)) ≤ (raw.map List.length).sum := by
  apply (mono (norm_sub _)).trans
  induction raw with
  | nil => simp [initial,mass]
  | cons c cs ih =>
    have step := union_mass {c.toFinset} (initial cs)
    have h := List.toFinset_card_le c
    simp only [initial,List.map_cons,List.toFinset_cons,List.sum_cons]
    change mass (insert c.toFinset (initial cs)) ≤ c.length + (cs.map List.length).sum
    have bound : mass (insert c.toFinset (initial cs)) ≤ c.toFinset.card+mass (initial cs) := by
      simpa [mass] using step
    omega


/-- At most one empty clause can appear in a clause set. Every other clause
contributes at least one literal slot. -/
theorem clauses_le (S : ClauseSet) : S.card ≤ mass S+1 := by
  let nonempty := S.erase ∅
  have size : nonempty.card ≤ mass nonempty := by
    have bound (c : Clause) (hc : c∈nonempty) : 1≤c.card := by
      exact card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hc).1)
    simpa [mass] using sum_le_sum bound
  have sub : nonempty ⊆ S := erase_subset ..
  by_cases h : (∅ : Clause) ∈ S
  · have eq : nonempty.card+1=S.card := card_erase_add_one h
    have := mono sub
    omega
  · simpa [nonempty,erase_eq_of_notMem h] using size.trans (Nat.le_succ _)

theorem candidate_space (S : ClauseSet) (M k : ℕ) (small : width k S) :
    (candidates S M).card ≤ (mass S+1)*2^k := by
  let groups := fun C : Clause => C.powerset.image (fun H => (C.card,H))
  have per (C : Clause) (hc : C∈S) : (groups C).card ≤ 2^k := by
    apply card_image_le.trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (small C hc)
  have total := card_biUnion_le (s:=S) (t:=groups)
  have sub : candidates S M ⊆ S.biUnion groups := filter_subset ..
  calc
    _ ≤ ∑ C ∈ S,(groups C).card := (card_le_card sub).trans total
    _ ≤ S.card*2^k := by simpa using sum_le_sum per
    _ ≤ _ := Nat.mul_le_mul_right _ (clauses_le S)


/-- The source accumulates immediately after a successful receipt. Failure
of a required leaf ends traversal, including after earlier successes. -/
def consume (eval : ClauseSet → Option ℕ) (M : ℕ) (hm : 2≤M) (stack : List ClauseSet)
    (acc : ℕ) : Option ℕ :=
  match stack with
  | [] => some acc
  | S::ss => match _eq : pick S M with
    | none => (eval S).bind (fun value => consume eval M hm ss (acc+value))
    | some (c,H) => consume eval M hm (splitB S c H::splitA S c H::ss) acc
termination_by potential stack
decreasing_by
  · exact pop_smaller ..
  · exact push_smaller (picked hm _eq) _

theorem successful_count (eval : ClauseSet → Option ℕ) (n M : ℕ) (hm : 2≤M)
    (leaf_sound : ∀ S, bounded n S → pick S M=none →
      ∀ v, eval S=some v → v=modelCount n S)
    (stack : List ClauseSet) (acc answer : ℕ) (ok : ∀ S∈stack,bounded n S)
    (success : consume eval M hm stack acc=some answer) :
    answer=acc+(stack.map (modelCount n)).sum := by
  induction stack using (walk.induct M hm) generalizing acc with
  | case1 => simpa [consume] using success.symm
  | case2 S tail eq ih =>
    rw [consume] at success
    split at success
    · cases e : eval S with
      | none => simp [e] at success
      | some v =>
        simp [e] at success
        have total := ih _ (fun T ht => ok T (List.mem_cons_of_mem _ ht)) success
        rw [leaf_sound S (ok S (List.mem_cons_self ..)) eq v e] at total
        simpa [Nat.add_assoc] using total
    · grind
  | case3 S tail c H eq ih =>
    rw [consume] at success
    split at success
    · grind
    · rename_i c' H' branch
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (branch.symm.trans eq))
      have good := ok S (List.mem_cons_self ..)
      have v := picked hm eq
      obtain ⟨a,b⟩ := child_bounds good v
      have core := core_bounded good v
      have valid : ∀ T∈splitB S c' H'::splitA S c' H'::tail,bounded n T := by
        simpa using And.intro b (And.intro a (fun T ht => ok T (List.mem_cons_of_mem _ ht)))
      have total := ih acc valid success
      simp only [List.map_cons,List.sum_cons] at total ⊢
      rw [split_count S n c' H' (fun C h z hz => (good C h z hz).1) (fun z hz => (core z hz).1)]
      omega


private theorem sqrt_exists (L : ℕ) : ∃ i : ℕ,L≤(i+1)^2 := ⟨L,by nlinarith [Nat.zero_le (L^2)]⟩

/-- The positive integer found by the quantitative appendix's square scan. -/
def denominator (n : ℕ) := Nat.find (sqrt_exists (max 1 (n-1).size))+1

theorem denominator_spec (n : ℕ) :
    0<denominator n ∧ max 1 (n-1).size ≤ (denominator n)^2 ∧
    ∀ d,0<d → d<denominator n → d^2 < max 1 (n-1).size := by
  refine ⟨Nat.zero_lt_succ _,Nat.find_spec (sqrt_exists _),?_⟩
  intro d pos earlier
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt pos)
  exact Nat.lt_of_not_ge (Nat.find_min (sqrt_exists _) (Nat.lt_of_succ_lt_succ earlier))

def parameter (n k : ℕ) := 2^SparseParameter.exponent k 1 (denominator n) (by decide)

private theorem parameter_ok (n k : ℕ) (hk : 2≤k) : 2≤parameter n k :=
  (SparseParameter.first_trial k 1 (denominator n) hk (by decide)).1

/-- Start the exact traversal at the first passing dyadic parameter, from
legal DIMACS rows of any density. The concrete leaf uses the fixed-density
network counter with its own degree fallback. -/
theorem scheduled_count (n k : ℕ) (hk : 2≤k) (raw : List (List ℤ))
    (valid : DIMACSBody.valid n raw) :
    count n (parameter n k) (parameter_ok n k hk) raw =
      Nat.card {x : Fin n → Bool // rawHolds (lookup n x) raw} :=
  exact_count _ _ _ _ valid


/-- Explicit occurrence bound for leaves reached with the source parameter.
For fixed k the scale is linear in the inverse sparsification tolerance. -/
theorem scheduled_occurrences (n k : ℕ) (hk : 2≤k) {root S : ClauseSet} {ss : List ClauseSet}
    (small : width k root) (reachable : Reach (parameter n k) root (S::ss))
    (stop : pick S (parameter n k)=none) (z : ℤ) :
    let F := SparseParameter.scale k (denominator n)
    (S.filter (fun C => z∈C)).card + (S.filter (fun C => -z∈C)).card ≤
      2*k*(16*F*(F.size+1))^(k-1) := by
  dsimp only
  have hm := parameter_ok n k hk
  have h := emitted_variable_bound hm small reachable stop z
  have cap := SparseParameter.selected_bound k 1 (denominator n) (by decide)
  have per (j : ℕ) (hj : j∈range k) :
      (parameter n k)^j ≤ (16*SparseParameter.scale k (denominator n)*
        ((SparseParameter.scale k (denominator n)).size+1))^(k-1) := by
    exact (Nat.pow_le_pow_right (by omega : 0<parameter n k)
      (by have := mem_range.mp hj; omega : j≤k-1)).trans (Nat.pow_le_pow_left cap _)
  have sum := sum_le_sum per
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  simpa only [Nat.cast_id,Nat.mul_assoc] using h.trans (Nat.mul_le_mul_left 2 sum)

end
end ModeCount.SparseTraversal
