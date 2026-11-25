import ModeCount.NativeIndex
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Coefficient-array semantics for manuscript/_ring_cpp.cpp.
The target may be any ring containing a root of the selected monic polynomial.
Only the live prefix is interpreted during descending reduction. -/
namespace ModeCount.NativeProduct
variable {S A : Type*} [CommRing S] [CommRing A]
variable (φ : S →+* A) (x : A)

def value (n : ℕ) (v : ℕ → S) : A :=
  ∑ j ∈ Finset.range n, φ (v j) * x^j

def addAt (v : ℕ → S) (i : ℕ) (d : S) : ℕ → S :=
  fun j => v j + if j = i then d else 0

theorem value_addAt (v : ℕ → S) {i n : ℕ} (hi : i < n) (d : S) :
    value φ x n (addAt v i d) = value φ x n v + φ d * x^i := by
  classical
  simp [value, addAt, map_add, add_mul, Finset.sum_add_distrib,
    apply_ite φ, ite_mul, Finset.mem_range.mpr hi]

/-- Ascending loop. The previous iterations update the array before step i. -/
def loop {T : Type*} (step : ℕ → T → T) (initial : T) : ℕ → T
  | 0 => initial
  | i+1 => step i (loop step initial i)

private theorem updates (n m : ℕ) (index : ℕ → ℕ) (delta : ℕ → S)
    (v : ℕ → S) (h : ∀ j < m, index j < n) :
    value φ x n (loop (fun j w => addAt w (index j) (delta j)) v m) =
    value φ x n v + ∑ j ∈ Finset.range m, φ (delta j) * x^(index j) := by
  induction m with
  | zero => simp [loop]
  | succ m ih =>
    rw [loop, value_addAt φ x _ (h m (by omega)), ih (fun j hj => h j (by omega)),
      Finset.sum_range_succ, add_assoc]

def convolve (e : ℕ) (l r : ℕ → S) [DecidableEq S] : ℕ → S :=
  loop (fun i v => if l i = 0 then v else
    loop (fun j w => addAt w (NativeIndex.productIndex i j) (l i * r j)) v e) (fun _ => 0) e

theorem convolution [DecidableEq S] (e : ℕ) (l r : ℕ → S) :
    value φ x (NativeIndex.productSize e) (convolve e l r) = value φ x e l * value φ x e r := by
  let row := fun i (v : ℕ → S) => if l i = 0 then v else
    loop (fun j w => addAt w (i+j) (l i * r j)) v e
  have rows (m : ℕ) (hm : m ≤ e) :
      value φ x (2*e-1) (loop row (fun _ => 0) m) =
      value φ x m l * value φ x e r := by
    induction m with
    | zero => simp [loop, value]
    | succ m ih =>
      rw [loop, show value φ x (m+1) l = value φ x m l + φ (l m)*x^m by
        simp [value, Finset.sum_range_succ], add_mul]
      dsimp only [row]
      split_ifs with hz
      · simpa [hz] using ih (by omega)
      · rw [updates φ x _ _ (fun j => m+j) (fun j => l m * r j) _ (by intros; omega),
          ih (by omega)]
        simp [value, Finset.mul_sum, pow_add, mul_comm, mul_left_comm, mul_assoc]
  exact rows e le_rfl

/-- The tap list is represented in increasing order by tap(0),...,tap(count-1). -/
def reduceAt [DecidableEq S] (mask : S → S) (count : ℕ) (tap : ℕ → ℕ)
    (offset e : ℕ) (v : ℕ → S) : ℕ → S :=
  let top := mask (v (e+offset))
  if top = 0 then v else loop (fun j w =>
    addAt w (NativeIndex.tapIndex (e+offset) e (tap j)) (-top)) v count

private theorem reduction_step [DecidableEq S] (mask : S → S) (hm : ∀ z, φ (mask z) = φ z)
    (e count : ℕ) (tap : ℕ → ℕ) (ht : ∀ j < count, tap j < e)
    (root : x^e + ∑ j ∈ Finset.range count, x^(tap j) = 0)
    (offset : ℕ) (v : ℕ → S) :
    value φ x (e+offset) (reduceAt mask count tap offset e v) =
    value φ x (e+offset+1) v := by
  rw [show value φ x (e+offset+1) v = value φ x (e+offset) v +
      φ (v (e+offset))*x^(e+offset) by simp [value, Finset.sum_range_succ]]
  simp only [reduceAt, NativeIndex.tapIndex, Nat.add_sub_cancel_left]
  split_ifs with hz
  · have h := hm (v (e+offset))
    rw [hz, map_zero] at h
    simp [← h]
  · rw [updates φ x _ _ (fun j => offset+tap j) _ _ (by
          intro j hj; have := ht j hj; omega)]
    have hroot : ∑ j ∈ Finset.range count, x^(tap j) = -(x^e) := by
      linear_combination root
    simp only [map_neg, hm, pow_add]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, hroot]
    ring

/-- Process the top live index e+n first. Higher stale slots never enter value. -/
def trim [DecidableEq S] (mask : S → S) (count : ℕ) (tap : ℕ → ℕ) (e : ℕ) :
    ℕ → (ℕ → S) → (ℕ → S)
  | 0,v => v
  | n+1,v => trim mask count tap e n (reduceAt mask count tap n e v)

theorem multiply [DecidableEq S] (mask : S → S) (hm : ∀ z, φ (mask z) = φ z)
    (e : ℕ) (he : 0 < e) (count : ℕ) (tap : ℕ → ℕ) (ht : ∀ j < count, tap j < e)
    (root : x^e + ∑ j ∈ Finset.range count, x^(tap j) = 0) (l r : ℕ → S) :
    value φ x e (fun i => mask (trim mask count tap e (e-1) (convolve e l r) i)) =
    value φ x e l * value φ x e r := by
  have trimmed (n : ℕ) (v : ℕ → S) :
      value φ x e (trim mask count tap e n v) = value φ x (e+n) v := by
    induction n generalizing v with
    | zero => simp [trim]
    | succ n ih =>
      rw [trim, ih, reduction_step φ x mask hm e count tap ht root]
      rfl
  simp only [value, hm]
  change value φ x e (trim _ _ _ _ _ _) = value φ x e l * value φ x e r
  rw [trimmed, show e+(e-1)=NativeIndex.productSize e by unfold NativeIndex.productSize; omega, convolution]

/-- Every wrap in the unsigned branch preserves the low p bits, subtraction included. -/
theorem word_mod (z : ℤ) (p : ℕ) (hp : p ≤ 64) :
    z % (2^64) % (2^p) = z % (2^p) :=
  Int.emod_emod_of_dvd z (pow_dvd_pow 2 hp)

open Polynomial

noncomputable def defining (p e count : ℕ) (tap : ℕ → ℕ) : Polynomial (ZMod (2^p)) :=
  X^e + ∑ j ∈ Finset.range count, X^(tap j)

private theorem root_relation (p e count : ℕ) (tap : ℕ → ℕ) :
    let θ := AdjoinRoot.root (defining p e count tap)
    θ^e + ∑ j ∈ Finset.range count, θ^(tap j) = 0 := by
  let f := defining p e count tap
  change (AdjoinRoot.root f)^e + ∑ j ∈ Finset.range count, (AdjoinRoot.root f)^(tap j) = 0
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^e + ∑ j ∈ Finset.range count, X^(tap j)) = 0 at h
  simpa only [map_add, map_sum, map_pow, AdjoinRoot.mk_X] using h

/-- Includes masking inputs and masking the emitted low coefficients. -/
theorem masked_inputs [DecidableEq S] (red : S →+* ZMod (2^p))
    (mask : S → S) (hm : ∀ z, red (mask z) = red z)
    (e : ℕ) (he : 0 < e) (count : ℕ) (tap : ℕ → ℕ) (ht : ∀ j < count, tap j < e)
    (l r : ℕ → S) :
    let f := defining p e count tap
    let φ := (AdjoinRoot.of f).comp red
    let θ := AdjoinRoot.root f
    value φ θ e (fun i => mask (trim mask count tap e (e-1)
      (convolve e (mask ∘ l) (mask ∘ r)) i)) = value φ θ e l * value φ θ e r := by
  dsimp only
  rw [multiply ((AdjoinRoot.of (defining p e count tap)).comp red) _ mask
    (fun z => congrArg (AdjoinRoot.of (defining p e count tap)) (hm z)) e he count tap ht
    (root_relation p e count tap)]
  simp only [value, Function.comp_apply, RingHom.comp_apply, hm]

def wideMask (p : ℕ) (z : ℤ) : ℤ := z % (2^p : ℕ)

theorem wide_mask (p : ℕ) (z : ℤ) :
    Int.castRingHom (ZMod (2^p)) (wideMask p z) = Int.castRingHom _ z :=
  ZMod.intCast_mod z (2^p)

abbrev Word := ZMod (2^64)

def wordMask (p : ℕ) (w : Word) : Word := (w.val &&& (2^p-1) : ℕ)

theorem word_mask (p : ℕ) (hp : p ≤ 64) (w : Word) :
    let red := ZMod.castHom (pow_dvd_pow (2 : ℕ) hp) (ZMod (2^p))
    red (wordMask p w) = red w := by
  dsimp only
  unfold wordMask
  rw [Nat.and_two_pow_sub_one_eq_mod, map_natCast, ZMod.natCast_mod,
    ← map_natCast (ZMod.castHom (pow_dvd_pow (2 : ℕ) hp) (ZMod (2^p))) w.val,
    ZMod.natCast_zmod_val]

/-- Loop result as Python integers before placement in the returned tuple. -/
def kernel [DecidableEq S] (mask : S → S) (e count : ℕ) (tap : ℕ → ℕ)
    (l r : ℕ → S) (i : ℕ) : S :=
  mask (trim mask count tap e (e-1) (convolve e (mask ∘ l) (mask ∘ r)) i)

def native (p e count : ℕ) (tap : ℕ → ℕ) (l r : ℕ → ℤ) (i : ℕ) : ℤ :=
  if p ≤ 64 then (kernel (wordMask p) e count tap
    (fun j => (l j : Word)) (fun j => (r j : Word)) i).val
  else kernel (wideMask p) e count tap l r i

theorem native_correct (p e count : ℕ) (he : 0 < e) (tap : ℕ → ℕ)
    (ht : ∀ j < count, tap j < e) (l r : ℕ → ℤ) :
    let f := defining p e count tap
    let φ := (AdjoinRoot.of f).comp (Int.castRingHom (ZMod (2^p)))
    let θ := AdjoinRoot.root f
    value φ θ e (native p e count tap l r) = value φ θ e l * value φ θ e r := by
  dsimp only
  by_cases hp : p ≤ 64
  · let red := ZMod.castHom (pow_dvd_pow (2 : ℕ) hp) (ZMod (2^p))
    have coeff (w : Word) : (w.val : ZMod (2^p)) = red w := by
      rw [← map_natCast red, ZMod.natCast_zmod_val]
    have h := masked_inputs red (wordMask p) (word_mask p hp) e he count tap ht
      (fun j => (l j : Word)) (fun j => (r j : Word))
    simpa only [value, native, if_pos hp, kernel, RingHom.comp_apply, Int.coe_castRingHom,
      Int.cast_natCast, coeff, map_intCast] using h
  · simpa only [value, native, if_neg hp, kernel] using
      masked_inputs (Int.castRingHom (ZMod (2^p))) (wideMask p) (wide_mask p)
        e he count tap ht l r

end ModeCount.NativeProduct
