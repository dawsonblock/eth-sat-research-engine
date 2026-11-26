import ModeCount.PythonPreflight
import ModeCount.PreflightRange
import ModeCount.ConcreteRecursion

namespace ModeCount.Creation.Admission
open PythonPreflight
open scoped Classical

/-- Return the admission decision and number of visited active depths.
The second component counts iterations; neither component materializes a trace. -/
def scan (H : ℕ) (check : ℕ → ℕ → Bool) (depth largest : ℕ) : Bool × ℕ :=
  if go : more H largest then
    if check depth largest then
      let r := scan H check (advance depth) (next largest)
      (r.1, r.2+1)
    else (false,1)
  else (true,0)
termination_by largest
decreasing_by
  apply Nat.div_lt_self _ (by decide : 1<8)
  have h : H < largest := by simpa [more] using go
  omega

noncomputable def checkLevel (s lam depth largest : ℕ) : Bool :=
  let H := leafLimit s lam
  let a := aSched lam depth
  active H (probe H) a (uSched lam depth) (degreeLimit s) && fits largest a (4*lam)

noncomputable def decision (C s lam : ℕ) :=
  scan (leafLimit s lam) (checkLevel s lam) start (root C s)

/-- The loop checks exactly the depths whose upper wire counts exceed H.
This includes the capacity test on the upper count and packing at H+1. -/
theorem scan_iff (H : ℕ) (check : ℕ → ℕ → Bool) (d m : ℕ) :
    (scan H check d m).1 = true ↔
    ∀ j, H < m/8^j → check (d+j) (m/8^j) = true := by
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    rw [scan.eq_def]
    by_cases go : H < m
    · have tt : more H m = true := by simpa [more] using go
      simp only [tt, ↓reduceDIte]
      have recurse := ih (m/8) (Nat.div_lt_self (by omega) (by decide)) (d+1)
      have sz (j : ℕ) : m/8/8^j = m/8^(j+1) := by rw [Nat.div_div_eq_div_mul,pow_succ']
      by_cases ok : check d m = true
      · simp only [ok, ↓reduceIte,advance,next,recurse]
        constructor
        · intro later j
          cases j with
          | zero => simpa using fun _ : H < m => ok
          | succ j => simpa only [sz, show d+1+j=d+(j+1) by omega, Nat.succ_eq_add_one] using later j
        · intro all j
          simpa only [sz, show d+1+j=d+(j+1) by omega, Nat.succ_eq_add_one] using all (j+1)
      · simp only [ok, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro all
        exact ok (by simpa using all 0 (by simpa using go))
    · have ff : ¬ more H m = true := by simpa [more] using go
      rw [dif_neg ff]
      simp only [true_iff]
      intro j hj
      exact False.elim (go (lt_of_lt_of_le hj (Nat.div_le_self _ _)))

/-- A bound on visits independent of which admission check first fails. -/
theorem scan_iterations (H : ℕ) (check : ℕ → ℕ → Bool) (d m n : ℕ)
    (bound : m < 8^n) : (scan H check d m).2 ≤ n := by
  induction n generalizing m d with
  | zero =>
    have z : m=0 := by simpa using bound
    subst m
    rw [scan.eq_def]; simp [more]
  | succ n ih =>
    rw [scan.eq_def]
    split
    · split
      · have b : m/8 < 8^n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using bound)
        exact Nat.succ_le_succ (ih (advance d) (next m) b)
      · omega
    · simp

theorem eventual_admission (C : ℕ) :
    ∃ limit, ∀ lam ≥ limit, ∀ s, 2^(lam-1) ≤ s → s ≤ 2^lam →
      (decision C s lam).1 = true := by
  obtain ⟨limit,h⟩ := preflight_range C
  refine ⟨limit,?_⟩
  intro lam hl s lo hi
  apply (scan_iff _ _ _ _).mpr
  intro j hj
  obtain ⟨⟨hu,ha,hm⟩,⟨hp,hd,hs⟩,cap⟩ := h lam hl s j lo hi hj
  simp only [start,Nat.zero_add,root,checkLevel,Bool.and_eq_true,active,probe,fits,decide_eq_true_eq,
    one_mul,not_le,not_or,not_not,not_lt,pow_two] at *
  exact ⟨⟨Nat.lt_succ_self _,⟨⟨hu,ha⟩,hm⟩, by simpa [Nat.mul_assoc] using hp,hd,hs⟩,cap⟩

/-- If global preflight sends a large-wire root to exhaustive contraction, its
size lies below a constant determined only by the fixed root constant. -/
theorem refused_size_bounded (C : ℕ) :
    ∃ bound, ∀ s lam, 2^(lam-1) ≤ s → s ≤ 2^lam →
      (decision C s lam).1 = false → s ≤ bound := by
  obtain ⟨limit,admits⟩ := eventual_admission C
  refine ⟨2^limit,?_⟩
  intro s lam lo hi refused
  by_cases hl : limit ≤ lam
  · have := admits lam hl s lo hi
    simp_all
  · exact hi.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Select direct evaluation throughout a declined run. On an admitted run
use the constructed packing policy. Both choices compute the same root. -/
theorem routed_contraction {ell lam : ℕ} {f : Polynomial ℤ} (s C : ℕ)
    (mf : f.Monic) (positive : 0<f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree=4*lam) (hell : 0<ell)
    (order : (T : Input (integralPolynomial f) ell) → Numbering T) (strong : Bool)
    (T : Input (integralPolynomial f) ell) :
    run (mf.map _) (fun U => if (decision C s lam).1 then
      (sourceRequest s lam U).map (compilePacked mf positive irr degree hell (order U) strong)
      else none) T = reduceUV (reduceScalar T.p) (integralPolynomial f) ell T.graph.contract :=
  run_correct _ _ T

end ModeCount.Creation.Admission
