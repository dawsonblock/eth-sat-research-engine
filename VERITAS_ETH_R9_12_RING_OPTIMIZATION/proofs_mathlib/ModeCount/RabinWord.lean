import ModeCount.BinaryPolynomial
import ModeCount.FieldSearch

namespace ModeCount.RabinWord
open BinaryPolynomial Polynomial
open scoped Polynomial

/-- State after k successive modular squares and all proper-divisor tests
through k. A false guard stays false. -/
def state (f d : ℕ) : ℕ → ℕ × Bool
  | 0 => (remainder 2 f,true)
  | k+1 =>
    let (y,ok) := state f d k
    let z := mulMod y y f
    let test := if (k+1) ∣ d ∧ k+1<d then
      decide (gcdSteps f.size (z ^^^ remainder 2 f) f=1) else true
    (z,ok && test)

def test (f d : ℕ) : Bool :=
  let (y,ok) := state f d d
  ok && (y == remainder 2 f)

private theorem x_word : decode 2=X := by
  have := decode_shift 1 1
  simpa using this

private theorem mk_rem (f : ℕ) (hf : f ≠ 0) (v : (ZMod 2)[X]) :
    AdjoinRoot.mk (decode f) (v %ₘ decode f) = AdjoinRoot.mk (decode f) v :=
  AdjoinRoot.mk_leftInverse (monic hf) (AdjoinRoot.mk (decode f) v)

private theorem residue (f d k : ℕ) (hf : f ≠ 0) :
    decode (state f d k).1 = X^(2^k) %ₘ decode f := by
  induction k with
  | zero => simp [state,(remainder_spec 2 f hf).1,x_word]
  | succ k ih =>
    change decode (mulMod _ _ _) = _
    rw [mulMod_spec _ _ _ hf,ih]
    apply modByMonic_eq_of_dvd_sub (monic hf)
    apply AdjoinRoot.mk_eq_mk.mp
    rw [map_mul,mk_rem f hf,pow_succ 2 k,pow_mul,pow_two,map_mul]

private theorem coprime_congr (f p q : (ZMod 2)[X]) (h : AdjoinRoot.mk f p=AdjoinRoot.mk f q) :
    IsCoprime f p ↔ IsCoprime f q := by
  obtain ⟨s,eq⟩ := AdjoinRoot.mk_eq_mk.mp h
  have eq' : p=q+f*s := by rw [←eq]; ring
  rw [eq',IsCoprime.add_mul_left_right_iff]

private theorem guard_correct (f d j : ℕ) (hf : f ≠ 0) :
    gcdSteps f.size ((state f d j).1 ^^^ remainder 2 f) f = 1 ↔
    IsCoprime (decode f) (FieldSearch.frob j) := by
  rw [gcd_spec _ _ _ le_rfl,isCoprime_comm,decode_xor,residue _ _ _ hf,(remainder_spec 2 f hf).1,x_word]
  apply coprime_congr
  rw [map_add,mk_rem f hf,mk_rem f hf,FieldSearch.frob,CharTwo.sub_eq_add,map_add]
  simp [Nat.card_eq_fintype_card]

private theorem guards (f d k : ℕ) (hf : f ≠ 0) :
    (state f d k).2=true ↔
    ∀ j, 0<j → j≤k → j<d → j∣d → IsCoprime (decode f) (FieldSearch.frob j) := by
  induction k with
  | zero => simp [state] <;> omega
  | succ k ih =>
    let z := (state f d (k+1)).1
    change ((state f d k).2 && (if (k+1)∣d ∧ k+1<d then decide
      (gcdSteps f.size (z ^^^ remainder 2 f) f = 1) else true))=true ↔ _
    simp only [Bool.and_eq_true,ih]
    by_cases g : (k+1)∣d ∧ k+1<d
    · rw [if_pos g,decide_eq_true_eq,show z=(state f d (k+1)).1 from rfl,guard_correct _ _ _ hf]
      constructor
      · rintro ⟨prev,last⟩ j hj bound less dv
        rcases Nat.eq_or_lt_of_le bound with rfl|lt
        · exact last
        · exact prev _ hj (by omega) less dv
      · intro all
        exact ⟨fun j h l => all j h (by omega),all _ (by omega) le_rfl g.2 g.1⟩
    · simp only [if_neg g,and_true]
      constructor
      · intro prev j hj l less dv
        apply prev j hj _ less dv
        by_contra! h
        have e : j=k+1 := by omega
        subst j
        exact g ⟨dv,less⟩
      · intro all j hj l; exact all j hj (by omega)

theorem test_correct (f d : ℕ) (hf : f ≠ 0) :
    test f d=true ↔ FieldSearch.passes (decode f) d := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,guards _ _ _ hf]
  have final : (state f d d).1=remainder 2 f ↔ decode f ∣ FieldSearch.frob d := by
    rw [←injective.eq_iff,residue _ _ _ hf,(remainder_spec 2 f hf).1,x_word]
    have eq : ∀ p q : (ZMod 2)[X], p %ₘ decode f=q %ₘ decode f ↔ decode f ∣ p-q := by
      intro p q
      constructor
      · intro h
        exact AdjoinRoot.mk_eq_mk.mp (by simpa only [mk_rem f hf] using congrArg (AdjoinRoot.mk (decode f)) h)
      · exact modByMonic_eq_of_dvd_sub (monic hf)
    rw [eq]
    simp [FieldSearch.frob,Nat.card_eq_fintype_card]
  rw [final]
  unfold FieldSearch.passes
  exact ⟨fun h => ⟨h.2,fun j pos lt => h.1 j pos lt.le lt⟩,
    fun h => ⟨fun j pos _ lt => h.2 j pos lt,h.1⟩⟩

def scan (d : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k+1, low => if test ((1 <<< d) ||| low) d then some low else scan d k (low+2)

def firstLow (d : ℕ) := scan d (2^(d-1)) 1

private theorem scan_order (d k low : ℕ) : scan d k low =
    (List.range' low k 2).find? (fun l => test ((1 <<< d) ||| l) d) := by
  induction k generalizing low with
  | zero => rfl
  | succ k ih => cases e : test ((1 <<< d) ||| low) d <;> simp [scan,List.range'_succ,List.find?_cons,ih,e]

theorem candidate_decode (d low : ℕ) (bound : low < 2^d) :
    decode ((1 <<< d) ||| low) = (FieldSearch.candidate d low).map Creation.modTwo := by
  ext j
  rw [coeff,coeff_map]
  simp only [FieldSearch.candidate,coeff_add,coeff_X_pow,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_or,Nat.testBit_two_pow]
  by_cases small : j<d
  · rw [ofFn_coeff_eq_val_of_lt _ small]
    have ne := small.ne
    cases low.testBit j <;> simp [ne,ne.symm]
  · have no := Nat.testBit_lt_two_pow (bound.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt small)))
    rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt small)]
    rcases eq_or_ne j d with rfl|e
    · simp [no]
    · simp [e,e.symm,no]

theorem firstLow_spec (d : ℕ) (hd : 0<d) : firstLow d = FieldSearch.search d := by
  classical
  rw [firstLow,scan_order,FieldSearch.search]
  have same (low : ℕ) (mem : low ∈ FieldSearch.lows d) :
      test ((1 <<< d) ||| low) d = decide (FieldSearch.passes ((FieldSearch.candidate d low).map Creation.modTwo) d) := by
    obtain ⟨j,b,rfl⟩ := List.mem_range'.mp mem
    have powEq : 2^d=2^(d-1)*2 := by conv_lhs => rw [show d=d-1+1 by omega,pow_succ]
    have sem := candidate_decode d (1+2*j) (by omega)
    have nz : ((1 <<< d) ||| (1+2*j)) ≠ 0 := by
      intro z
      rw [z,decode_zero] at sem
      exact ((FieldSearch.monic d _).map Creation.modTwo).ne_zero sem.symm
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,test_correct _ _ nz,sem])
  have congruence {α : Type} (xs : List α) (p q : α → Bool) (agree : ∀ x∈xs, p x=q x) :
      xs.find? p=xs.find? q := by
    induction xs with
    | nil => rfl
    | cons x tail ih =>
      simp only [List.find?_cons,agree x (List.mem_cons_self ..)]
      rw [ih (fun y mem => agree y (List.mem_cons_of_mem _ mem))]
  exact congruence _ _ _ same

end ModeCount.RabinWord
