import ModeCount.SourceEntryKernel
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Int.Interval

namespace ModeCount.SourceEntry
open Finset
open scoped Classical

/-- The runtime's factorial product for the signed derivative; shifting the
consecutive roots by a center does not change these integer differences. -/
theorem derivative_product (N c : ℕ) (hc : c<N) :
    (∏ j ∈ (range N).erase c, ((c:ℤ)-j)) =
      (c.factorial:ℤ) * ((-1:ℤ)^(N-1-c) * ((N-1-c).factorial:ℤ)) := by
  have split : (range N).erase c = range c ∪ Ico (c+1) N := by
    ext m; simp only [mem_erase,mem_range,mem_union,mem_Ico]; omega
  have disjoint : Disjoint (range c) (Ico (c+1) N) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_range,mem_Ico] at h1 h2; omega
  rw [split,prod_union disjoint]
  congr 1
  · rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, ← Finset.prod_range_reflect]
    apply prod_congr rfl; intro j hj
    have := mem_range.mp hj; omega
  · rw [prod_Ico_eq_prod_range, show N-(c+1)=N-1-c by omega,
        ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    rw [← show (∏ _j ∈ range (N-1-c), (-1:ℤ)) = (-1:ℤ)^(N-1-c) by simp,
      ← prod_mul_distrib]
    apply prod_congr rfl; intro j _
    push_cast; ring

theorem center_derivative (L : ℕ) (hl : 0<L) :
    (∏ j ∈ (range (2*L)).erase L, ((L:ℤ)-j)) =
      (-1:ℤ)^(L-1) * L.factorial * (L-1).factorial := by
  rw [derivative_product _ _ (by omega), show 2*L-1-L=L-1 by omega]
  ring

def roots (a : ℕ) := (List.range (2^(a+1))).map fun (j : ℕ) => (j:ℤ)-(2:ℤ)^a

private theorem roots_nodup (a : ℕ) : (roots a).Nodup := by
  unfold roots
  apply List.Nodup.map _ List.nodup_range
  intro i j hij; dsimp at hij; omega

theorem roots_grid (a : ℕ) : (roots a).toFinset=Ico (-(2:ℤ)^a) ((2:ℤ)^a) := by
  ext z
  simp only [List.mem_toFinset,roots,List.mem_map,List.mem_range,mem_Ico]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [pow_succ] at hj
    have hj' : (j:ℤ)<(2:ℤ)^a*2 := by exact_mod_cast hj
    omega
  · intro ⟨lo,hi⟩
    refine ⟨(z+2^a).toNat,?_,?_⟩
    · rw [pow_succ]
      have h : (z+(2:ℤ)^a).toNat < ((2:ℤ)^a*2).toNat := by omega
      exact_mod_cast h
    · omega

/-- Instantiation with the exact Python range(-L,L); assumptions only on
the actual node/offset and the successful inverse check. -/
theorem kernel_grid_mode {A : Type*} [CommRing A] (a i p : ℕ) (t d : ℤ) (b : ℕ) (z invOdd out : A)
    (char : (2:A)^p=0) (ht : t ∈ Ico (-(2:ℤ)^a) ((2:ℤ)^a)) (hd : d ∈ Ico (-(2:ℤ)^a) ((2:ℤ)^a))
    (ok : loopFactor (a+1) t d z*out=1) :
    SourceEntryKernelExpr.mode (kernelLoop (roots a) (a+1) p t d z invOdd)
      (SourceEntryKernelExpr.ratio ((2:A)^(i+1-val2 (t-d))) out) b =
    Normalized.value (Ico (-(2:ℤ)^a) ((2:ℤ)^a)) (a+1) t d z invOdd *
      ((2:A)^(i+1-val2 (t-d))*Ring.inverse (Normalized.factor (a+1) t d z))^b := by
  rw [← roots_grid] at hd ⊢
  apply kernel_mode _ (roots_nodup a) _ _ _ _ _ _ _ _ _ char _ (List.mem_toFinset.mp hd) ok
  intro s hs
  have mem := List.mem_toFinset.mpr hs
  rw [roots_grid,mem_Ico] at mem
  rw [mem_Ico] at ht
  have bound : |t-s| < (2:ℤ)^(a+1) := by rw [abs_lt,pow_succ]; omega
  apply Int.ofNat_lt.mp
  simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using bound

end ModeCount.SourceEntry
