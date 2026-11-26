import Mathlib.Tactic

namespace ModeCount.GreedyHashes

/-- An ordered index tuple has one coefficient bit per position. After any
hit on a violated clause, the first such bit pairs even and odd parity. -/
def evenChoices : List Bool → ℕ
  | [] => 1
  | hit :: rest => if hit then 2^rest.length else 2 * evenChoices rest

def parity (hits bits : List Bool) : Bool :=
  (hits.zipWith (· && ·) bits).foldr (· ^^ ·) false

def words {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun a => (words alphabet k).map (a :: ·)

theorem evenChoices_formula (hits : List Bool) :
    2 * evenChoices hits = 2^hits.length + (if true ∈ hits then 0 else 2^hits.length) := by
  induction hits with
  | nil => decide
  | cons h t ih =>
    cases h <;> simp [evenChoices,pow_succ] at * <;> split_ifs at * <;> omega

private theorem length_words {α} (a : List α) (k : ℕ) : (words a k).length=a.length^k := by
  induction k with
  | zero => simp [words]
  | succ k ih => simp [words,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

private theorem parity_cons (h b : Bool) (t bs : List Bool) :
    parity (h::t) (b::bs) = ((h && b) ^^ parity t bs) := rfl

theorem parity_count (hits : List Bool) :
    ((words [false,true] hits.length).filter fun bs => !(parity hits bs)).length=evenChoices hits := by
  induction hits with
  | nil => rfl
  | cons h t ih =>
    have part (l : List (List Bool)) : (l.filter (parity t)).length +
        (l.filter (fun b => !(parity t b))).length=l.length := by
      induction l with
      | nil => rfl
      | cons a tail rec => cases e : parity t a <;> simp [e] <;> omega
    have partition := part (words [false,true] t.length)
    have total := length_words [false,true] t.length
    have tally : ((words [false,true] t.length).filter (fun x => parity t x)).length + evenChoices t = 2^t.length := by
      rw [←ih,partition,total]; rfl
    cases h <;> simp [words,List.filter_map,parity_cons,evenChoices,Function.comp_def,ih] <;> omega

/-- All m^P index lists, including repeated indices. Store just the hit bits
for one assignment, retaining every duplicate in the counting measure. -/
private theorem missed (alphabet : List Bool) (k : ℕ) :
    ((words alphabet k).filter (fun l => !(l.contains true))).length =
      (alphabet.count false)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [pow_succ]
    simp only [words]
    let tails := words alphabet k
    have extend (a : List Bool) :
        ((a.flatMap fun b => tails.map (b :: ·)).filter (fun l => !(l.contains true))).length =
          a.count false * (tails.filter (fun l => !(l.contains true))).length := by
      induction a with
      | nil => simp
      | cons x xs rec =>
        cases x <;> simp [List.filter_append,List.filter_map,Function.comp_def,rec,Nat.add_mul,
          Nat.add_comm] at * <;> exact rec
    rw [extend,show (tails.filter (fun l => !(l.contains true))).length = _ from ih,Nat.mul_comm]

/-- Elementary integer replacement for the exponential miss-probability estimate. -/
theorem miss_bound (m w P : ℕ) (positive : 0<P) (weight : w≤m) (distance : m≤P*w) :
    2*(m-w)^P ≤ m^P := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le weight
  have expansion (k : ℕ) : s^(k+1)+(k+1)*w*s^k ≤ (w+s)^(k+1) := by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      have h := Nat.mul_le_mul_right (w+s) ih
      rw [pow_succ (w+s) (k+1)]
      calc
        _ ≤ (s^(k+1)+(k+1)*w*s^k)*(w+s) := by
          simp only [pow_succ]; nlinarith [Nat.zero_le ((k+1)*w*w*s^k)]
        _ ≤ _ := h
  cases P with
  | zero => omega
  | succ k =>
    have d : s ≤ (k+1)*w := by omega
    have h := Nat.mul_le_mul_right (s^k) d
    have e := expansion k
    simp only [Nat.add_sub_cancel_left,pow_succ] at *
    nlinarith

/-- Total accepted tests, counting all ordered index and coefficient lists. -/
def accepted (a : List Bool) (P : ℕ) : ℕ :=
  ((words a P).map fun hits =>
    ((words [false,true] hits.length).filter fun bs => !(parity hits bs)).length).sum

theorem accepted_exact (a : List Bool) (P : ℕ) :
    2*accepted a P=2^P*(a.length^P+(a.count false)^P) := by
  have lengths (k : ℕ) (xs : List Bool) (mem : xs ∈ words a k) : xs.length=k := by
    induction k generalizing xs with
    | zero => simp [words] at mem; simp [mem]
    | succ k ih =>
      obtain ⟨b,_,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
      simp [ih tail ht]
  have batch (ls : List (List Bool)) (h : ∀ x ∈ ls, x.length=P) :
      2*(ls.map evenChoices).sum =
        2^P*(ls.length + (ls.filter (fun l => !(l.contains true))).length) := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := evenChoices_formula x
      rw [h x (List.mem_cons_self ..)] at hx
      by_cases hit : true ∈ x <;>
        simp [hit,Nat.mul_add,Nat.mul_succ] at * <;> omega
  simp only [accepted,parity_count]
  rw [batch _ (lengths P),length_words,missed]

theorem quarter_rejected (a : List Bool) (P : ℕ) (hp : 0<P)
    (dist : a.length ≤ P*a.count true) : 4*accepted a P ≤ 3*(2*a.length)^P := by
  have count_all (xs : List Bool) : xs.count false+xs.count true=xs.length := by
    induction xs with
    | nil => rfl
    | cons b tail ih => cases b <;> simp_all <;> omega
  have counts := count_all a
  have miss := miss_bound a.length (a.count true) P hp (by omega) dist
  rw [show a.length-a.count true=a.count false by omega] at miss
  have h := Nat.mul_le_mul_left (2^P) miss
  have e := accepted_exact a P
  rw [mul_pow]
  nlinarith

/-- A candidate contains the clause choices and one coefficient bit per choice. -/
def candidates (m P : ℕ) :=
  (words (List.finRange m) P).flatMap fun indexes =>
    (words [false,true] P).map fun bits => (indexes,bits)

def passes {m : ℕ} (v : Fin m → Bool) (c : List (Fin m) × List Bool) :=
  !(parity (c.1.map v) c.2)

private theorem mapped_words {α β} (f : α → β) (xs : List α) (k : ℕ) :
    (words xs k).map (List.map f)=words (xs.map f) k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words,List.map_flatMap,List.flatMap_map,List.map_map]
    apply List.flatMap_congr
    intro x _
    rw [←ih,List.map_map]
    rfl

private theorem word_length {α} {a : List α} {x : List α} {k : ℕ} (h : x ∈ words a k) :
    x.length=k := by
  induction k generalizing x with
  | zero => simp [words] at h; simp [h]
  | succ k ih =>
    obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp mem
    simp [ih inside]

theorem candidates_length (m P : ℕ) : (candidates m P).length=(2*m)^P := by
  simp [candidates,List.length_flatMap,length_words,mul_pow,Nat.mul_comm]

theorem passes_count {m : ℕ} (v : Fin m → Bool) (P : ℕ) :
    ((candidates m P).filter (passes v)).length = accepted ((List.finRange m).map v) P := by
  simp only [candidates,List.filter_flatMap,List.length_flatMap,accepted,←mapped_words,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro xs mem
  simp [List.filter_map,passes,word_length mem,Function.comp_def]

private theorem count_as_positions {α} (l : List α) (p : α → Bool) :
    (Finset.univ.filter (fun i : Fin l.length => p (l.get i))).card = (l.filter p).length := by
  rw [Finset.card_filter]

  induction l with
  | nil => simp
  | cons a tail ih =>
    change (∑ i : Fin (tail.length+1), if p ((a::tail).get i) then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    cases eq : p a <;> simp [eq] at * <;> omega

/-- Double-count survivors. Minimizing total common zeros also minimizes
false survivors since every candidate has the same number of true models. -/
theorem greedy_step {X C : Type*} [Fintype C] [Nonempty C] (bad : Finset X)
    (survives : X → C → Bool) (pick : C) (models : ℕ)
    (best : ∀ c, models + (bad.filter (fun x => survives x pick)).card ≤
      models + (bad.filter (fun x => survives x c)).card)
    (localBound : ∀ x∈bad, 4*(Finset.univ.filter (fun c => survives x c)).card ≤ 3*Fintype.card C) :
    4*(bad.filter (fun x => survives x pick)).card ≤ 3*bad.card := by
  classical
  have sumBound := Finset.sum_le_sum localBound
  have minBound := Finset.sum_le_sum (s:=Finset.univ) fun c _ => Nat.mul_le_mul_left 4
    (Nat.le_of_add_le_add_left (best c))
  simp only [Finset.card_filter,Finset.mul_sum] at sumBound minBound ⊢
  rw [Finset.sum_comm] at sumBound
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sumBound minBound
  have p := Fintype.card_pos (α:=C)
  nlinarith [minBound.trans sumBound]

/-- After three rounds per variable, an integral survivor count is zero. -/
theorem no_false_survivors (n : ℕ) (pos : 0<n) (D : ℕ → ℕ)
    (initial : D 0 ≤ 2^n) (step : ∀ j, j<3*n → 4*D (j+1) ≤ 3*D j) : D (3*n)=0 := by
  have it (j : ℕ) (le : j ≤ 3*n) : 4^j*D j ≤ 3^j*D 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have s := Nat.mul_le_mul_left (4^j) (step j (by omega))
      simp only [pow_succ]
      nlinarith
  have bound := (it (3*n) le_rfl).trans (Nat.mul_le_mul_left _ initial)
  have gap : 3^(3*n)*2^n < 4^(3*n) := by
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  by_contra hn
  have h := Nat.mul_le_mul_left (4^(3*n)) (show 1 ≤ D (3*n) by omega)
  omega

/-- For actual ordered clause/bit tests, the minimum over candidate counts
removes the stated fraction. No probabilistic or row-uniqueness assumption. -/
theorem clause_step {X : Type*} {m P : ℕ} (hp : 0<P)
    (v : X → Fin m → Bool) (bad : Finset X) (models : ℕ)
    (distance : ∀ x∈bad, m ≤ P*((List.finRange m).map (v x)).count true)
    (pick : Fin (candidates m P).length)
    (best : ∀ j : Fin (candidates m P).length,
      models+(bad.filter (fun x => passes (v x) ((candidates m P).get pick))).card ≤
      models+(bad.filter (fun x => passes (v x) ((candidates m P).get j))).card) :
    4*(bad.filter (fun x => passes (v x) ((candidates m P).get pick))).card ≤ 3*bad.card := by
  letI : Nonempty (Fin (candidates m P).length) := ⟨pick⟩
  apply greedy_step bad (fun x j => passes (v x) ((candidates m P).get j)) pick models best
  intro x hx
  rw [count_as_positions,passes_count,Fintype.card_fin,candidates_length]
  have h := quarter_rejected ((List.finRange m).map (v x)) P hp (by simpa using distance x hx)
  simpa using h

section Reduction
variable {X : Type*} {m P : ℕ}
abbrev Index (m P : ℕ) := Fin (candidates m P).length

/-- The enumeration order is an input so ties include the interleaved order
of Python's product. Reordering tied candidates preserves the count. -/
def chosen (order : List (Index m P)) (nonempty : order ≠ [])
    (score : List (Index m P) → ℕ) (rows : List (Index m P)) :=
  order.minOn (fun j => score (j :: rows)) nonempty

def rounds (order : List (Index m P)) (nonempty : order ≠ [])
    (score : List (Index m P) → ℕ) : ℕ → List (Index m P)
  | 0 => []
  | k+1 =>
    let prev := rounds order nonempty score k
    chosen order nonempty score prev :: prev

def remaining (v : X → Fin m → Bool) (start : Finset X) : List (Index m P) → Finset X
  | [] => start
  | j :: rows => (remaining v start rows).filter fun x => passes (v x) ((candidates m P).get j)

private theorem remaining_subset (v : X → Fin m → Bool) (start : Finset X) (rows : List (Index m P)) :
    remaining v start rows ⊆ start := by
  induction rows with
  | nil => exact Finset.Subset.rfl
  | cons j rows ih => exact (Finset.filter_subset ..).trans ih

/-- An exact common-zero oracle and a distance-certified initial matrix
suffice for the deterministic 3n-round reduction, on every assignment set.
Only the oracle is consulted when choosing the next row. -/
theorem greedy_exact (n models : ℕ) (hn : 0<n) (hp : 0<P) (v : X → Fin m → Bool)
    (start : Finset X) (size : start.card ≤ 2^n)
    (distance : ∀ x∈start, m ≤ P*((List.finRange m).map (v x)).count true)
    (order : List (Index m P)) (nonempty : order ≠ []) (all : ∀ j, j∈order)
    (score : List (Index m P) → ℕ) (exactScore : ∀ rows, score rows=models+(remaining v start rows).card) :
    score (rounds order nonempty score (3*n))=models := by
  let r := rounds order nonempty score
  let D := fun j => (remaining v start (r j)).card
  have drop (j : ℕ) : 4*D (j+1) ≤ 3*D j := by
    let prev := r j
    let choice := chosen order nonempty score prev
    apply clause_step hp v (remaining v start prev) models
      (fun x mem => distance x (remaining_subset v start prev mem)) choice
    intro i
    have min := List.apply_minOn_le_of_mem (f:=fun k => score (k::prev)) (all i)
    change score (choice :: prev) ≤ score (i :: prev) at min
    simpa [exactScore,remaining] using min
  have done := no_false_survivors n hn D size (fun j _ => drop j)
  rw [exactScore]
  change models+D (3*n)=models
  omega

end Reduction
end ModeCount.GreedyHashes
