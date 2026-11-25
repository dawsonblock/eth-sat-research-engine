import ModeCount.NormalizedKernel

namespace ModeCount.Normalized
open Finset
variable {R : Type*} [CommRing R]

theorem kernel_lift (K n center d : ℕ) (S : Finset ℕ) (den : ℤ) (z invOdd : R)
    (bounds : ∀ m ∈ S, m < 2^K) (hn : n < 2^K) (hinv : (oddPart den:R)*invOdd=1)
    (balance : (∑ m ∈ S.erase d, if m=n then K else val2 ((n:ℤ)-m)) =
      val2 den + (if d=n then 0 else K-val2 ((n:ℤ)-d))) :
    let q := fun m : ℕ => (m:ℤ)-center
    (den:R) * value (S.image q) K (q n) (q d) z invOdd =
      ∏ m ∈ S.erase d, ((((n:ℤ)-m : ℤ):R) + (2:R)^K*z) := by
  classical
  let e := fun m : ℕ => if m=n then K else val2 ((n:ℤ)-m)
  let q := fun m : ℕ => (m:ℤ)-center
  have inj : Function.Injective q := by intro a b he; dsimp [q] at he; omega
  have heq (m : ℕ) : q n-q m=(n:ℤ)-m := by dsimp [q]; ring
  have norm (m : ℕ) (hm : m ∈ S) :
      (((n:ℤ)-m : ℤ):R) + (2:R)^K*z = 2^(e m)*factor K (q n) (q m) z := by
    by_cases h : m=n
    · subst m; simp [e,factor]
    · have hne : q m ≠ q n := fun he => h (inj he)
      rw [factor,if_neg hne,heq]
      have hm' := bounds m hm
      have hv := val2_lt (d := (n:ℤ)-m) (by omega) (show ((n:ℤ)-m).natAbs < 2^K by omega)
      rw [show e m = val2 ((n:ℤ)-m) by simp [e,h],mul_add,← mul_assoc,← pow_add,Nat.add_sub_cancel' hv.le]
      have HC := congrArg (fun a : ℤ => (a:R)) (eq_pow_mul_oddPart ((n:ℤ)-m))
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at HC
      rw [← HC]
  have hs : ∑ m ∈ S.erase d, e m = val2 den + (if q d=q n then 0 else K-val2 (q n-q d)) := by
    simpa only [inj.eq_iff,heq] using balance
  have castDen : (den : R) = 2^(val2 den)*(oddPart den:R) := by
    have H := congrArg (fun a : ℤ => (a:R)) (eq_pow_mul_oddPart den)
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using H
  change (den:R) * value (S.image q) K (q n) (q d) z invOdd =
    ∏ m ∈ S.erase d, ((((n:ℤ)-m : ℤ):R) + (2:R)^K*z)
  rw [prod_congr rfl (fun m hm => norm m (mem_of_mem_erase hm)),prod_mul_distrib,prod_pow_eq_pow_sum,hs]
  unfold value
  rw [← Finset.image_erase inj S d]
  rw [prod_image (fun _ _ _ _ he => inj he),castDen,pow_add]
  change (oddPart den:R)*invOdd = 1 at hinv
  linear_combination (norm := ring_nf)
    (2:R)^(val2 den) * 2^(if q d=q n then 0 else K-val2 (q n-q d)) *
      (∏ m ∈ S.erase d, factor K (q n) (q m) z) * hinv

end ModeCount.Normalized
