import ModeCount.SparsePathBudget
import ModeCount.SparseTreeGrowth

namespace ModeCount.SparseTreeSize
open Finset SourceCNF SparseTraversal SparseInsertions SparseMarks SparseHistory SparsePathBudget
open SparseParameter SparseTreeGrowth
open scoped Classical
noncomputable section

def leaves (M : ℕ) (hm : 2≤M) (S : ClauseSet) : ℕ :=
  match e : pick S M with
  | none => 1
  | some (c,H) => leaves M hm (splitA S c H) + leaves M hm (splitB S c H)
termination_by mass S
decreasing_by all_goals first | exact (decreases _ _ _ (picked hm e)).1 | exact (decreases _ _ _ (picked hm e)).2

private theorem stopped {M : ℕ} (hm : 2≤M) {S : ClauseSet} (e : pick S M=none) :
    leaves M hm S=1 := by
  rw [leaves]
  split <;> grind

private theorem branched {M c : ℕ} (hm : 2≤M) {S : ClauseSet} {H : Clause} (e : pick S M=some (c,H)) :
    leaves M hm S=leaves M hm (splitA S c H)+leaves M hm (splitB S c H) := by
  rw [leaves]
  split <;> grind

private theorem positive (M : ℕ) (hm : 2≤M) (S : ClauseSet) : 0<leaves M hm S := by
  induction S using (leaves.induct M hm) with
  | case1 S e => rw [stopped hm e]; decide
  | case2 S c H e a b => rw [branched hm e]; omega

/-- Each pop or push consumes exactly one occurrence from the unfolded binary tree. -/
theorem traversal {M steps : ℕ} {root : ClauseSet} {ss : List ClauseSet} (hm : 2≤M)
    (run : Steps M root steps ss) :
    steps+(ss.map (fun S => 2*leaves M hm S-1)).sum=2*leaves M hm root-1 := by
  induction run with
  | initial => simp
  | @pop t S ss _ e ih =>
    have eq : leaves M hm S=1 := stopped hm e
    simp only [List.map_cons,List.sum_cons,eq] at ih
    omega
  | @push t S ss c H _ e ih =>
    have eq : leaves M hm S=leaves M hm (splitA S c H)+leaves M hm (splitB S c H) := branched hm e
    have a := positive M hm (splitA S c H)
    have b := positive M hm (splitB S c H)
    simp only [List.map_cons,List.sum_cons,eq] at ih ⊢
    omega

private theorem cost_pos (k M : ℕ) (hk : 2≤k) : 0<SparseParameter.cost k M := by
  have term := single_le_sum (f:=fun j => (3*M)^j) (fun j _ => Nat.zero_le _)
    (show 0∈range (k-1) by simp; omega)
  simp only [pow_zero] at term
  unfold SparseParameter.cost; omega

private theorem bound {root : ClauseSet} {M n k : ℕ} (hm : 2≤M) (hk : 2≤k)
    (red : Reduced root) (legal : bounded n root) (small : width k root) :
    (leaves M hm root : ℝ)≤capacity (SparseParameter.cost k M*M) (SparseParameter.cost k M*n) (gamma k*n/M) 0 0 := by
  let Q := SparseParameter.cost k M*M
  let D := SparseParameter.cost k M*n
  let R := gamma k*n/M
  have qpos : 1≤Q := Nat.mul_pos (cost_pos _ _ hk) (by omega)
  have estimate (S : ClauseSet) : ∀ {ds old T}, Path M root ds S old T →
      (leaves M hm S : ℝ)≤capacity Q D R ds.length (ds.count true) := by
    induction S using (leaves.induct M hm) with
    | case1 S e =>
      intro ds old T p
      have eq : leaves M hm S=1 := stopped hm e
      rw [eq,Nat.cast_one]
      exact one_le_capacity qpos ..
    | case2 S c H e ihA ihB =>
      intro ds old T p
      have pa := Path.take p e false
      have pb := Path.take p e true
      have a := ihA pa
      have b := ihB pb
      have both := path_limits pb hm hk red legal small
      have d1 : ds.length<D := both.1
      have r1 : ds.count true<R := by
        change ds.count true+1≤gamma k*n/M
        apply (Nat.le_div_iff_mul_le (by omega : 0<M)).mpr
        simpa using both.2
      have eq : leaves M hm S=leaves M hm (splitA S c H)+leaves M hm (splitB S c H) := branched hm e
      rw [eq,Nat.cast_add,←fork_capacity qpos d1 r1]
      exact add_le_add (by simpa [child] using a) (by simpa [child] using b)
  exact estimate root Path.start

/-- For rational σ = num/den, the first dyadic trial gives L^den ≤ 2^(num*n).
The DFS visits at most 2L−1 nodes, including on an unsatisfiable formula. -/
theorem selected_tree {n k num den : ℕ} (hk : 2≤k) (hn : 0<num) (_hd : 0<den)
    (root : ClauseSet) (red : Reduced root) (legal : bounded n root) (small : width k root) :
    let M := 2^exponent k num den hn
    let hm := (first_trial k num den hk hn).1
    (leaves M hm root)^den≤2^(num*n) ∧
    ∀ steps ss, Steps M root steps ss → steps+1≤2*leaves M hm root := by
  dsimp only
  let M := 2^exponent k num den hn
  have spec := first_trial k num den hk hn
  have hm : 2≤M := spec.1
  have gs : 0<gamma k := by simpa [gamma,SparseParameter.cost] using cost_pos k 1 hk
  have powcap : 4*(SparseParameter.cost k M*M)≤2^(bits k M) := by
    have lt := Nat.lt_size_self (4*SparseParameter.cost k M*M-1)
    unfold bits
    rw [←Nat.mul_assoc]; omega
  refine ⟨amplify (cost_pos _ _ hk) gs (by omega : 0<M) powcap spec.2.1.2
    (bound hm hk red legal small),?_⟩
  intro steps ss run
  have h := traversal hm run
  change steps+1≤2*leaves M hm root
  have := positive M hm root
  omega

/-- The node counter of the scheduled DFS on normalized signed input. -/
theorem scheduled_steps {n k steps : ℕ} (hk : 2≤k) (root : ClauseSet)
    (legal : bounded n (antichain root)) (small : width k (antichain root))
    {ss} (run : Steps (parameter n k) (antichain root) steps ss) :
    (steps+1)^(denominator n)≤2^(denominator n+n) := by
  obtain ⟨l,s⟩ := selected_tree (num:=1) hk (by decide) (denominator_spec n).1
    (antichain root) (normalized _) legal small
  have up := Nat.pow_le_pow_left (s steps ss run) (denominator n)
  rw [mul_pow] at up
  rw [pow_add]
  exact up.trans (Nat.mul_le_mul_left _ (by simpa using l))

/-- Subexponential node count: every positive fixed exponent denominator q
eventually works for every admissible input and traversal prefix. -/
theorem subexponential_steps (q : ℕ) : ∃ N : ℕ, ∀ n≥N, ∀ k≥2,
    ∀ (root : ClauseSet), bounded n (antichain root) → width k (antichain root) →
    ∀ {steps ss}, Steps (parameter n k) (antichain root) steps ss → (steps+1)^q≤2^n := by
  refine ⟨max (2*q) (2^((2*q)^2)+1),?_⟩
  intro n hn k hk root legal small steps ss run
  let d := denominator n
  have dp : 0<d := (denominator_spec n).1
  have qn : 2*q≤n := le_of_max_le_left hn
  have qd : 2*q≤d := by
    by_contra! less
    have le : (n-1).size≤d^2 := (le_max_right ..).trans (denominator_spec n).2.1
    have bad := Nat.size_le.mp (le.trans (Nat.pow_le_pow_left less.le 2))
    have large := le_of_max_le_right hn
    omega
  have er : (n+d)*q≤n*d := by
    have a := Nat.mul_le_mul_left n qd
    have b := Nat.mul_le_mul_right d qn
    nlinarith
  have cap := scheduled_steps hk root legal small run
  apply (Nat.pow_le_pow_iff_left dp.ne').mp
  calc
    ((steps+1)^q)^d = ((steps+1)^d)^q := by simp only [←pow_mul,mul_comm]
    _ ≤ (2^(d+n))^q := Nat.pow_le_pow_left cap _
    _ ≤ (2^n)^d := by
      simp only [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by simpa [add_comm] using er)

end
end ModeCount.SparseTreeSize
