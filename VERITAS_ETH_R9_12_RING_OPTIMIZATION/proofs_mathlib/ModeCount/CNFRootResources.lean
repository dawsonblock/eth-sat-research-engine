import ModeCount.CNFArity
import ModeCount.CNFNormalizeTwice
import ModeCount.CNFNumbering
import ModeCount.SourceCostTree

namespace ModeCount.CNFRootResources
open SourceCNF CNFOrdered CNFChain Creation Finset Real
open scoped Classical
noncomputable section

variable {n : ℕ} (rows : List (List ℤ))
local notation "freq" => @CNFPositions.uses rows n
local notation "G" => layout freq (CNFPositions.owner rows) (CNFPositions.sign rows)

/-- Clause-side wires have exactly the original port positions as indices. -/
theorem clause_arity (ok : DIMACSBody.valid n rows) (r : Fin rows.length) :
    Fintype.card {e : Wire freq // (G).row e=.inl r}=(rows.get r).length := by
  let eq := CNFPositions.occurrenceEquiv rows ok
  let wire (i : Fin (rows.get r).length) : {e : Wire freq // (G).row e=.inl r} :=
    ⟨(.inl (eq.symm ⟨r,i⟩),false), by
      change Sum.inl (eq (eq.symm ⟨r,i⟩)).1=_
      rw [eq.apply_symm_apply]⟩
  have bij : Function.Bijective wire := by
    constructor
    · intro i j h
      have e : eq.symm ⟨r,i⟩=eq.symm ⟨r,j⟩ :=
        Sum.inl.inj (congrArg (fun w => (Subtype.val w : Wire freq).1) h)
      have pos := eq.symm.injective e
      cases pos
      rfl
    · rintro ⟨⟨o|b,t⟩,h⟩
      · cases t with
        | true => cases h
        | false =>
          have owner : (eq o).1=r := Sum.inl.inj h
          generalize z : eq o=loc at owner
          obtain ⟨a,i⟩ := loc
          change a=r at owner
          subst a
          exact ⟨i,Subtype.ext (by simp [wire,←z])⟩
      · cases h
  simpa using (Fintype.card_congr (Equiv.ofBijective wire bij)).symm

def root (f : Polynomial ℤ) := rootInput G f (n+1)

theorem degree_bound (ok : DIMACSBody.valid n rows) (f : Polynomial ℤ) (k : ℕ)
    (width : ∀ r : Fin rows.length, (rows.get r).length ≤ k) :
    degreeOK (root (n:=n) rows f) (max 3 k) := by
  constructor
  · rintro (r|j) <;> rw [←Nat.card_eq_fintype_card]
    · change Nat.card {e : Wire freq // (G).row e=Sum.inl r} ≤ max 3 k
      simpa only [←Nat.card_eq_fintype_card] using
        (clause_arity rows ok r).le.trans ((width r).trans (Nat.le_max_right 3 k))
    · obtain ⟨v,j⟩ := j
      change Nat.card {e : Wire freq // row freq (CNFPositions.owner rows) e=Sum.inr ⟨v,j⟩} ≤ max 3 k
      simpa only [←Nat.card_eq_fintype_card] using
        (junction_arity freq (CNFPositions.owner rows) v j).le.trans
          ((Nat.min_le_left ..).trans (Nat.le_max_left 3 k))
  · intro b
    rw [←Nat.card_eq_fintype_card]
    change Nat.card {e : Wire freq // e.1=b} ≤ max 3 k
    simpa only [←Nat.card_eq_fintype_card] using
      (column_arity freq b).le.trans ((by decide : 2 ≤ 3).trans (Nat.le_max_left 3 k))

/-- Failure of the degree check restricts enumeration to a finite range
depending only on the clause width. -/
theorem exceptional_size (ok : DIMACSBody.valid n rows) (f : Polynomial ℤ) (k : ℕ)
    (width : ∀ r : Fin rows.length, (rows.get r).length ≤ k)
    (exception : ¬degreeOK (root (n:=n) rows f) (degreeLimit (size n rows))) :
    (size n rows)^9 < (max 3 k)^10 := by
  have degree := degree_bound rows ok f k width
  have less : degreeLimit (size n rows) < max 3 k := by
    by_contra! le
    exact exception ⟨fun r => (degree.1 r).trans le,fun c => (degree.2 c).trans le⟩
  exact (degreeLimit_spec _).trans_lt (Nat.pow_lt_pow_left less (by decide))

/-- Instantiate the general execution-tree call bound at a constructed CNF
root, discharging the input size and precision premises from clause width. -/
theorem fixed_width_calls (k : ℕ) :
    let C := max 2 (4*k)
    ∃ cut, ∀ {n : ℕ} (rows : List (List ℤ)) (ok : DIMACSBody.valid n rows)
        (width : ∀ r : Fin rows.length, (rows.get r).length ≤ k) (f : Polynomial ℤ),
      let s := size n rows
      let lam := (s-1).size
      cut ≤ lam → ∀ tree, SourceCost.Execution s lam (root (n:=n) rows f) tree →
        (tree.size:ℝ) ≤ exp ((2^11*(2*π*√34)*C+1)*s/√(lam:ℝ)) := by
  let C := max 2 (4*k)
  have C2 : 2 ≤ C := Nat.le_max_left ..
  obtain ⟨cut,bnd⟩ := SourceCost.execution_calls C (by omega)
  refine ⟨cut,?_⟩
  intro n rows ok width f
  let s := size n rows
  let lam := (s-1).size
  have large : 2 ≤ s := Nat.le_max_left ..
  have lower : 2^(lam-1) ≤ s := by
    have positive : 0<lam := Nat.size_pos.mpr (by omega)
    have h := Nat.lt_size.mp (show lam-1<(s-1).size by omega)
    omega
  have upper : s ≤ 2^lam := by
    change s ≤ 2^(s-1).size
    have := Nat.lt_size_self (s-1)
    omega
  have m : (root (n:=n) rows f).wires ≤ C*s :=
    (CNFPositions.wire_bound rows ok k width).trans
      (Nat.mul_le_mul (Nat.le_max_right ..) ((Nat.le_add_left ..).trans (Nat.le_max_right ..)))
  have p : n+1 ≤ C*s := by
    have hn : n ≤ s := (Nat.le_add_right ..).trans (Nat.le_max_right ..)
    have twice := Nat.mul_le_mul_right s C2
    omega
  dsimp only
  intro enough tree ran
  exact bnd lam enough lower upper rfl (.root _ rfl m (Nat.zero_lt_succ _) p) ran

/-- Bounds in the caller's original DIMACS parameters. Tautology removal,
duplicate clauses and the immediate empty-clause result all preserve them. -/
theorem declared_size (raw : List (List ℤ)) (k density : ℕ)
    (valid : DIMACSBody.valid n raw) (width : ∀ c∈raw,c.length ≤ k)
    (promise : raw.length ≤ density*n) :
    let rows := CNFPositions.canonical raw
    size n rows ≤ max 2 ((density+1)*n) ∧
    Fintype.card (Wire (@CNFPositions.uses rows n)) ≤ 4*k*(density*n) := by
  let rows := CNFPositions.canonical raw
  have cn := (CNFPositions.normalized_clause_count raw).trans promise
  have wire := CNFPositions.wire_bound rows (CNFPositions.canonical_valid raw valid) k
    (fun r => CNFPositions.normalized_width k raw width _ (rows.get_mem r))
  exact ⟨max_le_max_left _ (by rw [Nat.add_mul,one_mul]; omega),
    wire.trans (Nat.mul_le_mul_left _ cn)⟩

end
end ModeCount.CNFRootResources
