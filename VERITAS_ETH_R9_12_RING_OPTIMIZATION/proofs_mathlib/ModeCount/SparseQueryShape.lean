import ModeCount.TannerReduction
import ModeCount.TannerLayout

namespace ModeCount.SparseQueryShape
open Finset TannerClause SourceCNF SparseTraversal SparseQueryValue ClauseParity GreedyHashes SparseGreedyCount
open scoped Classical
noncomputable section
variable {m n B k : ℕ}

def clauseVars (n : ℕ) (C : Clause) := positive n C ∪ negative n C

theorem clause_width (C : Clause) : (clauseVars n C).card≤2*C.card := by
  have inj : Function.Injective (@lit n) := by
    intro x y h; apply Fin.ext
    change Int.ofNat (x.val+1)=Int.ofNat (y.val+1) at h
    exact Nat.succ.inj (Int.ofNat.inj h)
  have p : (positive n C).card≤C.card := card_le_card_of_injOn lit
    (fun _ h => (mem_filter.mp h).2) inj.injOn
  have q : (negative n C).card≤C.card := card_le_card_of_injOn (fun i => -lit i)
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ eq => inj (neg_inj.mp eq))
  exact (card_union_le ..).trans (by omega)

theorem leaf_density (S : ClauseSet) (valid : bounded n S) (nonempty : ∅∉S)
    (width : SparseTraversal.width k S) (terminal : pick S B=none) (hb : 2≤B) :
    S.card≤(2*∑ j∈range k,B^j)*n := by
  let family := fun i : Fin n => S.filter (fun C => lit i∈C) ∪ S.filter (fun C => -lit i∈C)
  have cover : S ⊆ univ.biUnion family := by
    intro C hc
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr (show C≠∅ from fun e => nonempty (e ▸ hc))
    obtain ⟨nz,bd⟩ := valid _ hc z hz
    cases z with
    | ofNat a =>
      cases a with
      | zero => simp at nz
      | succ a => exact mem_biUnion.mpr ⟨⟨a,bd⟩,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨hc,hz⟩)⟩
    | negSucc a => exact mem_biUnion.mpr ⟨⟨a,bd⟩,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨hc,hz⟩)⟩
  have each (i : Fin n) : (family i).card≤2*∑ j∈range k,B^j :=
    (card_union_le ..).trans (terminal_variable hb terminal width (lit i))
  exact (card_le_card cover).trans (card_biUnion_le.trans (by
    simpa [Nat.mul_comm] using sum_le_sum (s:=univ) (fun i _ => each i)))

private theorem expanded (xs : List (Fin n)) (ms : List (Monomial n)) (V : Finset (Fin n))
    (p : ∀ i∈xs,i∈V) (q : ∀ w∈ms,w⊆V) : ∀ w∈expand xs ms,w⊆V := by
  induction xs generalizing ms with
  | nil => exact q
  | cons x xs ih =>
    apply ih _ (fun i hi => p i (List.mem_cons_of_mem _ hi))
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact q _ h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact insert_subset (p x (List.mem_cons_self ..)) (q _ ht)

private theorem fold_sub (terms : List (Monomial n)) (acc : Finset (Monomial n)) :
    terms.foldl toggle acc ⊆ acc ∪ terms.toFinset := by
  induction terms generalizing acc with
  | nil => simp
  | cons a as ih =>
    intro w hw
    rcases mem_union.mp (ih _ hw) with h|h
    · by_cases ha : a∈acc
      · exact mem_union_left _ (mem_of_mem_erase (by simpa [toggle,ha] using h))
      · rcases mem_insert.mp (by simpa [toggle,ha] using h : w∈insert a acc) with rfl|hw
        · simp
        · exact mem_union_left _ hw
    · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))

def terms (S : ClauseSet) (n : ℕ) (j : Fin S.card) :=
  expand (positive n (allRows S j)).sort [negative n (allRows S j)]

theorem row_scope (S : ClauseSet) (small : SparseTraversal.width k S) (r : Row S.card) :
    (scope (equation (terms S n) r)).card ≤ (SparseGreedyCount.selected r.1 r.2).length*(2*k) := by
  let ids := SparseGreedyCount.selected r.1 r.2
  let vars := fun j : Fin S.card => clauseVars n (allRows S j)
  have per (j) : (vars j).card≤2*k := (clause_width _).trans (Nat.mul_le_mul_left _ (small _ (allRows S j).property))
  have sub : scope (equation (terms S n) r) ⊆ ids.toFinset.biUnion vars := by
    intro v hv
    obtain ⟨w,hw,hit⟩ := mem_biUnion.mp hv
    have mem := fold_sub (ids.flatMap (terms S n)) ∅ hw
    obtain ⟨j,hj,inside⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (by simpa using mem))
    have inc := expanded ((positive n (allRows S j)).sort (· ≤ ·)) [negative n (allRows S j)] (vars j)
      (fun i hi => mem_union_left _ (by simpa using hi))
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact subset_union_right)
      w inside hit
    exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr hj,inc⟩
  have le := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (s:=ids.toFinset) (fun j _ => per j)))
  simpa only [sum_const,nsmul_eq_mul] using le.trans (by
    simpa using Nat.mul_le_mul_right (2*k) ids.toFinset_card_le)

private theorem selected_len (xs : List (Fin m)) (bs : List Bool) : (SparseGreedyCount.selected xs bs).length≤xs.length := by
  induction xs generalizing bs with
  | nil => simp [SparseGreedyCount.selected]
  | cons a xs ih =>
    cases bs with
    | nil => simp [SparseGreedyCount.selected]
    | cons b bs => cases b <;> simp [SparseGreedyCount.selected]; all_goals have := ih bs; omega

private theorem word_len {α : Type} {a : List α} {xs : List α} {p : ℕ} (h : xs∈words a p) : xs.length=p := by
  induction p generalizing xs with
  | zero => simp [words] at h; simp [h]
  | succ p ih =>
    obtain ⟨x,_,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨prev,mem,rfl⟩ := List.mem_map.mp hit
    simp [ih mem]

private theorem candidate_len {P : ℕ} (idx : Index m P) :
    let r := (candidates m P).get idx
    (SparseGreedyCount.selected r.1 r.2).length≤P := by
  obtain ⟨xs,hx,h⟩ := List.mem_flatMap.mp ((candidates m P).get_mem idx)
  obtain ⟨bs,_,eq⟩ := List.mem_map.mp h
  dsimp only
  rw [←eq]
  exact (selected_len xs bs).trans_eq (word_len hx)

private theorem asRow_length (mask : Finset (Fin m)) :
    (SparseGreedyCount.selected (TannerGreedy.asRow mask).1 (TannerGreedy.asRow mask).2).length=mask.card := by
  have sel (xs : List (Fin m)) : SparseGreedyCount.selected xs (xs.map fun i => decide (i∈mask))=xs.filter (fun i => decide (i∈mask)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases h : a∈mask <;> simp [SparseGreedyCount.selected,h,ih]
  unfold TannerGreedy.asRow
  dsimp only
  rw [sel]
  let l := (List.finRange m).filter (fun i => decide (i∈mask))
  have uniq := (List.nodup_finRange m).filter (fun i => decide (i∈mask))
  have all : l.toFinset=mask := by ext; simp [l]
  exact (List.toFinset_card_of_nodup uniq).symm.trans (congrArg card all)

theorem query_bounds (S : ClauseSet) (hn : 0<n) (hb : 0<B) (hm : 0<S.card)
    (small : SparseTraversal.width k S) (density : S.card≤B*n)
    (base : List (Row S.card)) (mat : TannerProgram.matrix hm hb=some base)
    (indices : List (Index S.card (TannerProgram.budget S.card B))) (steps : indices.length≤3*n) :
    let rows := rowList indices ++ base
    rows.length≤6*n ∧ ∀ j : Fin rows.length,
      (scope (equation (terms S n) (rows.get j))).card ≤
        max (TannerProgram.budget S.card B) (TannerSearch.degree S.card B)*(2*k) := by
  dsimp only
  obtain ⟨R,rhit,_⟩ := TannerSearch.local_result hm hb
  obtain ⟨sh,shit,_⟩ := TannerSearch.shift_result hm hb
  have eq : base=TannerGreedy.initial sh R (TannerSearch.room hm hb) := by simpa [TannerProgram.matrix,rhit,shit] using mat.symm
  subst base
  constructor
  · rw [List.length_append,TannerLayout.row_count, rowList,List.length_map]
    have := TannerSearch.row_budget hm hb hn density
    omega
  · intro j
    apply (row_scope S small _).trans (Nat.mul_le_mul_right _ ?_)
    rcases List.mem_append.mp ((rowList indices ++ _).get_mem j) with h|h
    · obtain ⟨idx,_,eq⟩ := List.mem_map.mp h
      rw [←eq]
      exact (candidate_len idx).trans (le_max_left ..)
    · obtain ⟨side,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,_,eq⟩ := List.mem_map.mp h
      rw [←eq,asRow_length]
      exact (TannerLayout.row_width ..).trans (le_max_right ..)

theorem rounds_length {m P} (o : List (Index m P)) (ne : o≠[]) (score : List (Index m P) → ℕ) (i : ℕ) :
    (rounds o ne score i).length=i := by induction i <;> simp [rounds, *]

end
end ModeCount.SparseQueryShape
