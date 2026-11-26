import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Size
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

namespace ModeCount.BinaryPolynomial
open Polynomial
open scoped Polynomial

noncomputable def decode (a : ℕ) : (ZMod 2)[X] :=
  ofFn a.size fun i => if a.testBit i.val then 1 else 0

theorem coeff (a j : ℕ) : (decode a).coeff j = if a.testBit j then 1 else 0 := by
  by_cases h : j < a.size
  · exact ofFn_coeff_eq_val_of_lt _ h
  · have no := Nat.testBit_lt_two_pow ((Nat.lt_size_self a).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)))
    simp [decode,ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h),no]

theorem injective : Function.Injective decode := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun f : (ZMod 2)[X] => f.coeff i) eq
  simp only [coeff] at h
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

@[simp] theorem decode_zero : decode 0=0 := by ext j; simp [coeff]
@[simp] theorem decode_one : decode 1=1 := by
  ext j
  cases j <;> simp [coeff,Nat.testBit_succ,Polynomial.coeff_one]

theorem decode_xor (a b : ℕ) : decode (a ^^^ b)=decode a+decode b := by
  ext j
  simp only [coeff,coeff_add,Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

theorem decode_shift (a k : ℕ) : decode (a <<< k)=decode a*X^k := by
  ext j
  simp only [coeff,coeff_mul_X_pow',Nat.testBit_shiftLeft]
  by_cases h : k ≤ j <;> simp [h,coeff]

theorem wordSize {a : ℕ} (h : a ≠ 0) : a.size=a.log2+1 := by
  have hi := Nat.size_le.mpr (Nat.lt_log2_self (n:=a))
  have lo := Nat.lt_size.mpr (Nat.log2_self_le h)
  omega

theorem natDegree {a : ℕ} (h : a ≠ 0) : (decode a).natDegree=a.log2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have no := Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (n:=2) (by decide) (show a.log2+1 ≤ j by omega)))
    simp [coeff,no]
  · simp [coeff,Nat.testBit_log2 h]

theorem monic {a : ℕ} (h : a ≠ 0) : (decode a).Monic := by
  change (decode a).coeff (decode a).natDegree=1
  simp [natDegree h,coeff,Nat.testBit_log2 h]

/-- The Python remainder loop cancels the leading bit in each iteration. -/
def cancel (a f : ℕ) := a ^^^ (f <<< (a.size-f.size))

theorem cancel_size {a f : ℕ} (ha : a ≠ 0) (hf : f ≠ 0) (hle : f.size ≤ a.size) :
    (cancel a f).size < a.size := by
  rw [wordSize ha]
  apply Nat.lt_succ_of_le
  apply Nat.size_le.mpr
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  have sa := wordSize ha
  have sf := wordSize hf
  have shift : a.size-f.size ≤ j := by omega
  simp only [cancel,Nat.testBit_xor,Nat.testBit_shiftLeft,ge_iff_le,shift,decide_true,Bool.true_and]
  rcases Nat.eq_or_lt_of_le hj with e|gt
  · subst j
    rw [show a.log2-(a.size-f.size)=f.log2 by omega,Nat.testBit_log2 ha,Nat.testBit_log2 hf]
    rfl
  · have high {x j : ℕ} (lt : x.log2 < j) : x.testBit j=false :=
      Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) lt))
    rw [high gt,high (show f.log2 < j-(a.size-f.size) by omega)]
    rfl

def remSteps (f : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => if a ≠ 0 ∧ f.size ≤ a.size then remSteps f k (cancel a f) else a

def remainder (a f : ℕ) := remSteps f a.size a

theorem remainder_spec (a f : ℕ) (hf : f ≠ 0) :
    decode (remainder a f) = decode a %ₘ decode f ∧ (remainder a f).size < f.size := by
  have step (k a : ℕ) (ha : a.size ≤ k) :
      decode (remSteps f k a) = decode a %ₘ decode f ∧ (remSteps f k a).size < f.size := by
    induction k generalizing a with
    | zero =>
      have := Nat.size_le.mp ha
      have az : a=0 := by simp at this; omega
      subst a
      simp [remSteps,Nat.size_pos.mpr (Nat.pos_of_ne_zero hf)]
    | succ k ih =>
      rw [remSteps]
      split
      · rename_i guard
        have smaller := cancel_size guard.1 hf guard.2
        obtain ⟨eq,lt⟩ := ih (cancel a f) (by omega)
        refine ⟨eq.trans (modByMonic_eq_of_dvd_sub (monic hf) ?_),lt⟩
        rw [cancel,decode_xor,decode_shift,add_sub_cancel_left]
        exact dvd_mul_right _ _
      · rename_i guard
        have lt : a.size < f.size := by
          by_cases az : a=0
          · simpa [az] using Nat.size_pos.mpr (Nat.pos_of_ne_zero hf)
          · push Not at guard; exact guard az
        refine ⟨((modByMonic_eq_self_iff (monic hf)).mpr ?_).symm,lt⟩
        by_cases az : a=0
        · rw [az,decode_zero,degree_zero,degree_eq_natDegree (monic hf).ne_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree (monic az).ne_zero,degree_eq_natDegree (monic hf).ne_zero,
            natDegree az,natDegree hf]
          rw [wordSize az,wordSize hf] at lt
          exact_mod_cast (show a.log2 < f.log2 by omega)
  exact step _ _ le_rfl

theorem low_high (b : ℕ) : decode b =
    (if b.testBit 0 then (1 : (ZMod 2)[X]) else 0) + decode (b >>> 1)*X := by
  ext j
  cases j with
  | zero => cases hb : b.testBit 0 <;> simp [coeff,hb]
  | succ j => cases hb : b.testBit 0 <;> simp [coeff,hb,Polynomial.coeff_one,Nat.add_comm]

theorem shr_size {b : ℕ} (hb : b ≠ 0) : (b >>> 1).size < b.size := by
  have s := wordSize hb
  rw [s]
  apply Nat.lt_succ_of_le
  apply Nat.size_le.mpr
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
  exact Nat.lt_log2_self

def productSteps : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, z => z
  | k+1, a, b, z => if b=0 then z else
      productSteps k (a <<< 1) (b >>> 1) (if b.testBit 0 then z ^^^ a else z)

theorem product_spec (k a b z : ℕ) (enough : b.size ≤ k) :
    decode (productSteps k a b z)=decode z+decode a*decode b := by
  induction k generalizing a b z with
  | zero =>
    have := Nat.size_le.mp enough
    have eq : b=0 := by simp at this; omega
    simp [productSteps,eq]
  | succ k ih =>
    rw [productSteps]
    split
    · rename_i e; simp [e]
    · rename_i e
      rw [ih _ _ _ (by have := shr_size e; omega),decode_shift,pow_one]
      conv_rhs => rw [low_high b]
      cases hb : b.testBit 0 <;> simp [decode_xor,hb] <;> ring

def mulMod (a b f : ℕ) := remainder (productSteps b.size a b 0) f

theorem mulMod_spec (a b f : ℕ) (hf : f ≠ 0) :
    decode (mulMod a b f)=(decode a*decode b) %ₘ decode f := by
  rw [mulMod,(remainder_spec _ _ hf).1,product_spec _ _ _ _ le_rfl,decode_zero,zero_add]

def gcdSteps : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k+1, a, b => if b=0 then a else gcdSteps k b (remainder a b)

theorem unit_iff (a : ℕ) : IsUnit (decode a) ↔ a=1 := by
  constructor
  · intro h
    have nz : a ≠ 0 := by rintro rfl; simpa using h
    exact injective (((monic nz).eq_one_of_isUnit h).trans decode_one.symm)
  · rintro rfl; simp

theorem gcd_spec (k a b : ℕ) (enough : b.size ≤ k) :
    gcdSteps k a b=1 ↔ IsCoprime (decode a) (decode b) := by
  induction k generalizing a b with
  | zero =>
    have := Nat.size_le.mp enough
    have eq : b=0 := by simp at this; omega
    simp [gcdSteps,eq,isCoprime_zero_right,unit_iff]
  | succ k ih =>
    rw [gcdSteps]
    split
    · rename_i eq; simp [eq,isCoprime_zero_right,unit_iff]
    · rename_i nz
      have spec := remainder_spec a b nz
      rw [ih _ _ (by omega),spec.1,isCoprime_comm]
      nth_rewrite 2 [← modByMonic_add_div (decode a) (decode b)]
      exact IsCoprime.add_mul_left_left_iff.symm

end ModeCount.BinaryPolynomial
