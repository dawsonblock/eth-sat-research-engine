import ModeCount.SparseQueryValue
import ModeCount.ClauseParity

namespace ModeCount.SparseGreedyCount
open GreedyHashes SparseQueryValue ClauseParity Finset
open scoped Classical
noncomputable section

abbrev Assignment (n : ℕ) := Finset (Fin n)
abbrev Row (m : ℕ) := List (Fin m) × List Bool
variable {n m P : ℕ}
def truth (x : Assignment n) (i : Fin n) := decide (i∈x)
def violation (clauses : Fin m → List (Monomial n)) (x : Assignment n) (j : Fin m) :=
  evaluate (truth x) (clauses j) != 0

def selected : List (Fin m) → List Bool → List (Fin m)
  | j::js,b::bs => if b then j::selected js bs else selected js bs
  | _,_ => []

def equation (clauses : Fin m → List (Monomial n)) (row : Row m) :=
  foldTerms ((selected row.1 row.2).flatMap clauses)

private theorem two_values (z : ZMod 2) : z=0 ∨ z=1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem selected_eval (x : Assignment n) (clauses : Fin m → List (Monomial n))
    (js : List (Fin m)) (bs : List Bool) :
    ((selected js bs).map (fun j => evaluate (truth x) (clauses j))).sum =
      bit (parity (js.map (violation clauses x)) bs) := by
  induction js generalizing bs with
  | nil => simp [selected,parity,bit]
  | cons j js ih =>
    cases bs with
    | nil => simp [selected,parity,bit]
    | cons b bs =>
      have shift : parity ((j::js).map (violation clauses x)) (b::bs) =
          ((violation clauses x j && b) ^^ parity (js.map (violation clauses x)) bs) := rfl
      rw [shift]
      rcases two_values (evaluate (truth x) (clauses j)) with h|h <;>
        cases b <;> cases tail : parity (js.map (violation clauses x)) bs <;>
        simp [selected,ih,violation,h,bit,tail,CharTwo.add_self_eq_zero]

private theorem count_terms (x : Assignment n) (s : Finset (Monomial n)) :
    (hits s x : ZMod 2)=∑ t∈s,term (truth x) t := by
  have point (t : Monomial n) : term (truth x) t = if t ⊆ x then 1 else 0 := by
    simp only [term,truth,decide_eq_true_eq]
    have same : (∀ i∈t,i∈x) ↔ t ⊆ x := ⟨fun h _ hi => h _ hi,fun h _ hi => h hi⟩
    by_cases ok : t ⊆ x
    · rw [if_pos (same.mpr ok),if_pos ok]
    · rw [if_neg (fun h => ok (same.mp h)),if_neg ok]
  simp [hits,point]

theorem row_passes (x : Assignment n) (clauses : Fin m → List (Monomial n)) (r : Row m) :
    Even (hits (equation clauses r) x) ↔ passes (violation clauses x) r=true := by
  have zero (z : ℤ) : Even z ↔ (z : ZMod 2)=0 := by
    rw [even_iff_two_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  rw [zero,count_terms,equation,row_equation,selected_eval]
  cases h : parity (r.1.map (violation clauses x)) r.2 <;> simp [passes,h,bit]

variable (clauses : Fin m → List (Monomial n)) (base : List (Row m))

def good : Finset (Assignment n) := univ.filter fun x => ∀ j,violation clauses x j=false
def acceptedRows (rows : List (Row m)) : Finset (Assignment n) :=
  univ.filter fun x => ∀ r∈rows,passes (violation clauses x) r=true

def bad := acceptedRows clauses base \ good clauses

private theorem good_passes (x : Assignment n) (hx : x∈good clauses) (r : Row m) :
    passes (violation clauses x) r=true := by
  have zeros := (mem_filter.mp hx).2
  have all (js : List (Fin m)) (bs : List Bool) : parity (js.map (violation clauses x)) bs=false := by
    induction js generalizing bs with
    | nil => rfl
    | cons j js ih =>
      cases bs with
      | nil => rfl
      | cons b bs =>
        change ((violation clauses x j && b) ^^ parity (js.map _) bs)=false
        simp [zeros,ih]
  simp [passes,all]

def rowList (indices : List (Index m P)) := indices.map (candidates m P).get

def score (indices : List (Index m P)) : ℕ :=
  let rows := rowList indices ++ base
  let sys := fun j : Fin rows.length => equation clauses (rows.get j)
  (storedRead _ (storedValue sys)).val

theorem score_card (indices : List (Index m P)) :
    score clauses base indices = (acceptedRows clauses (rowList indices ++base)).card := by
  unfold score
  rw [stored_exact_count]
  congr 1
  ext x
  simp only [models,acceptedRows,mem_filter,mem_univ,true_and,row_passes]
  exact ⟨fun h r mem => by obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem; exact h j,
    fun h j => h _ (List.get_mem ..)⟩

private theorem survivors (indices : List (Index m P)) :
    remaining (violation clauses) (bad clauses base) indices =
      acceptedRows clauses (rowList indices++base) \ good clauses := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    ext x
    simp [remaining,ih,rowList,acceptedRows,mem_sdiff,mem_filter]
    tauto

/-- The selector now evaluates every candidate with the sparse common-zero
functional. The distance premise concerns only words kept by the initial checks. -/
theorem exact_count (hn : 0<n) (hp : 0<P)
    (dist : ∀ x∈bad clauses base,m ≤ P*((List.finRange m).map (violation clauses x)).count true)
    (order : List (Index m P)) (hne : order ≠ []) (all : ∀ j,j∈order) :
    let query := score clauses base (P:=P)
    query (rounds order hne query (3*n))=(good clauses).card := by
  have size : (bad clauses base).card ≤ 2^n := by simpa [Assignment] using card_le_univ (bad clauses base)
  refine greedy_exact n _ hn hp (violation clauses) (bad clauses base) size dist order hne all _ ?_
  intro rows
  have subset : good clauses ⊆ acceptedRows clauses (rowList rows++base) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,fun r _ => good_passes clauses x hx r⟩
  rw [score_card,survivors,card_sdiff_of_subset subset]
  have := card_le_card subset
  omega

/-- If the candidate list can be at least as long as the clause list, a single
violation already meets the distance threshold for any initial parity rows. -/
theorem short_range (hn : 0<n) (hp : 0<P) (short : m ≤ P)
    (order : List (Index m P)) (hne : order ≠ []) (all : ∀ j,j∈order) :
    let query := score clauses base (P:=P)
    query (rounds order hne query (3*n))=(good clauses).card := by
  apply exact_count clauses base hn hp _ order hne all
  intro x hx
  have fail := (mem_sdiff.mp hx).2
  simp only [good,mem_filter,mem_univ,true_and,not_forall] at fail
  obtain ⟨j,badBit⟩ := fail
  have bitOne : violation clauses x j=true := by cases e : violation clauses x j <;> simp_all
  have mem : true ∈ (List.finRange m).map (violation clauses x) :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,bitOne⟩
  exact short.trans (Nat.le_mul_of_pos_right _ (List.count_pos_iff.mpr mem))

/-- Instantiation with signed CNF, counting assignments on all n declared
variables, with repeats, tautologies and empty clauses allowed. -/
theorem signed_count (pos : Fin m → List (Fin n)) (neg : Fin m → Monomial n)
    (hn : 0<n) (hp : 0<P) (short : m ≤ P)
    (order : List (Index m P)) (hne : order ≠ []) (all : ∀ j,j∈order) :
    let terms := fun j => expand (pos j) [neg j]
    let query := score terms base (P:=P)
    query (rounds order hne query (3*n)) =
      (univ.filter (fun x : Assignment n => ∀ j,¬((∀ i∈pos j,i∉x) ∧ (∀ i∈neg j,i∈x)))).card := by
  dsimp only
  rw [short_range _ base hn hp short order hne all]
  apply congrArg card
  ext x
  simp [good,violation,clause_value,truth]


end
end ModeCount.SparseGreedyCount
