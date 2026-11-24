import ModeCount.HermiteShells
import ModeCount.HermiteDyadic
import Mathlib.Data.Nat.ModEq

namespace ModeCount.Hermite
open Finset

/-- The shell of v₂(x-c) is a single residue class; the centre itself is
excluded even for level zero because mathlib totalizes v₂(0). -/
theorem valuation_shell (x c v : ℕ) :
    (x ≠ c ∧ padicValInt 2 ((x:ℤ)-c) = v) ↔
      (x % 2^(v+1) = (c+2^v) % 2^(v+1)) := by
  change _ ↔ x ≡ c+2^v [MOD 2^(v+1)]
  rw [Nat.modEq_iff_dvd]
  push_cast
  let B : ℤ := 2^v
  have hB : B ≠ 0 := pow_ne_zero _ (by decide)
  have hn (d : ℤ) : B ∣ d ↔ d=0 ∨ v ≤ padicValInt 2 d := padicValInt_dvd_iff _ _
  have hn' (d : ℤ) : B*2 ∣ d ↔ d=0 ∨ v+1 ≤ padicValInt 2 d := by
    simpa [B, pow_succ] using padicValInt_dvd_iff (p := 2) (v+1) d
  change _ ↔ B*2 ∣ (c:ℤ)+B-x
  constructor
  · rintro ⟨hne, he⟩
    obtain ⟨k,hk⟩ := (hn ((x:ℤ)-c)).mpr (Or.inr he.ge)
    have odd : ¬ 2 ∣ k := by
      rintro ⟨j,hj⟩
      have h := (hn' ((x:ℤ)-c)).mp ⟨j, by rw [hk, hj]; ring⟩
      omega
    obtain ⟨j,hj⟩ : Odd k := by exact Int.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using odd)
    exact ⟨-j, by linear_combination (norm := ring_nf) -hk - B*hj⟩
  · rintro ⟨j,hj⟩
    have hk : (x:ℤ)-c = B*(1-2*j) := by linear_combination (norm := ring_nf) -hj
    have hd : (x:ℤ)-c ≠ 0 := by rw [hk]; exact mul_ne_zero hB (by omega)
    have hle := (hn ((x:ℤ)-c)).mp ⟨_, hk⟩
    have hnot : ¬ B*2 ∣ (x:ℤ)-c := by
      rintro ⟨k,hk'⟩
      rw [hk, mul_assoc] at hk'
      have := mul_left_cancel₀ hB hk'
      omega
    rw [hn'] at hnot
    exact ⟨by omega, by omega⟩

private theorem val_neg (z : ℤ) : padicValInt 2 (-z) = padicValInt 2 z := by simp [padicValInt]

/-- Counts after removing both the origin representative and the node. -/
theorem grid_shell_count (v d c t : ℕ) (hv : padicValInt 2 ((t:ℤ)-c) < v) :
    (((range (2^(v+1+d))).erase c).erase t |>.filter
      (fun x : ℕ => padicValInt 2 ((x:ℤ)-c) = v)).card = 2^d := by
  classical
  rw [← shell_count v d c]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_erase, mem_range, ← valuation_shell]
  grind

private theorem val_bounded {x c N : ℕ} (hx : x < 2^N) (hc : c < 2^N) (he : x ≠ c) :
    padicValInt 2 ((x:ℤ)-c) < N := by
  by_contra! h
  have hd := (padicValInt_dvd_iff (p:=2) N ((x:ℤ)-c)).mpr (Or.inr h)
  have hle := Nat.le_of_dvd (show 0 < ((x:ℤ)-c).natAbs by omega) (Int.natAbs_dvd_natAbs.mpr hd)
  change (2:ℕ)^N ≤ ((x:ℤ)-c).natAbs at hle
  omega

/-- The valuation trichotomy follows from x = (x-t)+t in characteristic zero. -/
private theorem val_cases {x c t : ℕ} (hx : x ≠ c) (hx' : x ≠ t) (ht : t ≠ c) :
    let l := padicValInt 2 ((x:ℤ)-c)
    let r := padicValInt 2 ((t:ℤ)-x)
    let i := padicValInt 2 ((t:ℤ)-c)
    (l=r ∧ l≤i) ∨ (l=i ∧ i<r) ∨ (r=i ∧ i<l) := by
  dsimp only
  let A : ℤ := (x:ℤ)-c
  let B : ℤ := (t:ℤ)-x
  have he : (A:ℚ)+B = ((t:ℤ)-c : ℤ) := by dsimp [A,B]; push_cast; ring
  have hn : (A:ℚ)+B ≠ 0 := by rw [he]; exact_mod_cast (show (t:ℤ)-c ≠ 0 by omega)
  have h := padicValRat.min_le_padicValRat_add (p:=2) hn
  have hh := padicValRat.add_eq_min (p:=2) hn
    (show (A:ℚ) ≠ 0 by exact_mod_cast (show A ≠ 0 by dsimp [A]; omega))
    (show (B:ℚ) ≠ 0 by exact_mod_cast (show B ≠ 0 by dsimp [B]; omega))
  rw [he] at h hh
  simp only [padicValRat.of_int, A, B] at h hh
  omega

/-- Exact weighted logarithmic loss on the complete centred grid, indexed by
x in [0,2^(a+1)). Taking c=2^a is the signed manuscript grid. -/
theorem grid_outer_loss (i k n h c t : ℕ) (hc : c < 2^(i+n+1)) (ht : t < 2^(i+n+1))
    (hne : t ≠ c) (hi : padicValInt 2 ((t:ℤ)-c) = i) :
    let S := ((range (2^(i+n+1))).erase c).erase t
    (∑ x ∈ S, ((h*(i+k-padicValInt 2 ((x:ℤ)-c)) : ℕ):ℤ) *
      ((padicValInt 2 ((x:ℤ)-c):ℤ)-(padicValInt 2 ((t:ℤ)-x):ℤ))) =
      -((h*weighted k n : ℕ):ℤ) := by
  classical
  dsimp only
  apply loss_from_shells
  · intro x hx
    simp only [mem_erase, mem_range] at hx
    simpa [hi] using val_cases hx.2.1 hx.1 hne
  · intro x hx
    simp only [mem_erase, mem_range] at hx
    have := val_bounded hx.2.2 hc hx.2.1
    omega
  · intro x hx
    simp only [mem_erase, mem_range] at hx
    have := val_bounded ht hx.2.2 (Ne.symm hx.1)
    omega
  · intro j hj
    have hlt := mem_range.mp hj
    have hd : i+(j+1)+1+(n-1-j) = i+n+1 := by omega
    have hv : padicValInt 2 ((c:ℤ)-t) = i := by rw [← neg_sub (t:ℤ) c, val_neg, hi]
    constructor
    · simpa only [hd] using grid_shell_count (i+(j+1)) (n-1-j) c t (by omega)
    · have hflip (x : ℕ) : padicValInt 2 ((t:ℤ)-x) = padicValInt 2 ((x:ℤ)-t) := by
        rw [← neg_sub (x:ℤ) t, val_neg]
      simp_rw [hflip]
      rw [show ((range (2^(i+n+1))).erase c).erase t = ((range (2^(i+n+1))).erase t).erase c by ext x; simp [and_left_comm]]
      simpa only [hd] using grid_shell_count (i+(j+1)) (n-1-j) t c (by omega)

def point (c x : ℕ) : ℚ := ((x:ℤ)-c : ℤ)
def grid (N c : ℕ) : Finset ℚ := ((range (2^N)).erase c).image (point c)
def taper (u h : ℕ) (v : ℚ) := h*(u-(padicValRat 2 v).toNat)

private theorem point_inj (c : ℕ) : Function.Injective (point c) := by
  intro a b e
  simp [point] at e
  exact e

private theorem nonzero_grid (N c : ℕ) : 0 ∉ grid N c := by
  intro hz
  obtain ⟨x,hx,hzero⟩ := mem_image.mp hz
  apply (ne_of_mem_erase hx)
  apply point_inj c
  simpa [point] using hzero

private theorem point_val (c x : ℕ) : padicValRat 2 (point c x) = padicValInt 2 ((x:ℤ)-c) :=
  padicValRat.of_int

private theorem diff_val (c t x : ℕ) :
    padicValRat 2 (point c t-point c x) = (padicValInt 2 ((t:ℤ)-x):ℤ) := by
  have hh : point c t-point c x = ((t:ℤ)-x : ℤ) := by simp [point]
  rw [hh, padicValRat.of_int]

theorem grid_outer_valuation (i k n h c t : ℕ) (hc : c < 2^(i+n+1)) (ht : t < 2^(i+n+1))
    (hne : t ≠ c) (hi : padicValInt 2 ((t:ℤ)-c) = i) :
    padicValRat 2 ((outer (grid (i+n+1) c) (taper (i+k) h) (point c t)).eval 0) =
      -((h*weighted k n : ℕ):ℤ) := by
  rw [outer_origin_val _ _ _ (nonzero_grid _ _)]
  unfold grid
  rw [← image_erase (point_inj c), Finset.sum_image (point_inj c).injOn]
  simpa only [taper, point_val, diff_val, Int.toNat_natCast] using grid_outer_loss i k n h c t hc ht hne hi

open Polynomial
open scoped Polynomial

/-- The loss is sharp for the actual normalized Hermite product and its local
reciprocal. Use c=2^(i+n) for the manuscript representatives, u=i+k, a=i+n,
and m+1=hk. The conclusion covers all rational jet weights simultaneously. -/
theorem grid_sharp_jet (i k n h c t m : ℕ) (hc : c < 2^(i+n+1)) (ht : t < 2^(i+n+1))
    (hne : t ≠ c) (hi : padicValInt 2 ((t:ℤ)-c) = i) (hm : m+1 = h*k) :
    let S := grid (i+n+1) c
    let q := taper (i+k) h
    let α := (2:ℚ)^(i+n+1)
    let node := point c t
    let E := outer S q node
    let recip :=  inverseJet (E.comp (C α * X + C node)) (q node)
    let G := h*weighted k n + m*(n+1)
    (∀ j, (2:ℚ)^G * weight (E.eval 0) (-node/α) recip.coeff m j ∈ twoIntegral) ∧
      padicValRat 2 (weight (E.eval 0) (-node/α) recip.coeff m m) = -(G:ℤ) := by
  classical
  dsimp only
  let N := i+n+1
  let S := grid N c
  let q := taper (i+k) h
  let α := (2:ℚ)^N
  let node := point c t
  have hn : node ≠ 0 := by simpa [node, point, sub_ne_zero] using hne
  have hv : padicValRat 2 node = (i:ℤ) := by rw [point_val, hi]
  have htq : q node = m+1 := by simp [q, taper, hv, hm]
  have ha : α ≠ 0 := pow_ne_zero _ (by decide)
  have hvα : padicValRat 2 α = (N:ℤ) := by
    rw [padicValRat.pow]; simp [show padicValRat 2 2 = 1 from padicValRat.self (p:=2) (by decide)]
  have hscale : ∀ v ∈ S.erase node, α/(node-v) ∈ twoIntegral := by
    intro v hv'
    have hd := sub_ne_zero.mpr (ne_of_mem_erase hv').symm
    change 0 ≤ padicValRat 2 (α/(node-v))
    rw [padicValRat.div ha hd, hvα]
    obtain ⟨x,hx,hv'⟩ := mem_image.mp (mem_of_mem_erase hv')
    subst v
    rw [diff_val]
    have hxt : t ≠ x := by intro e; subst x; exact hd (sub_self _)
    have hb := val_bounded ht (mem_range.mp (mem_of_mem_erase hx)) hxt
    dsimp [N] at *
    omega
  obtain ⟨_, r, _, hr⟩ := reciprocal_over_subring twoIntegral S q node α hscale
  let localE := (outer S q node).comp (C α*X+C node)
  have hloc : localE.eval 0 = 1 := by simp [localE, outer_self]
  have hrec0 : (inverseJet localE (q node)).coeff 0 = 1 := by
    rw [htq, coeff_zero_eq_eval_zero]
    simp [inverseJet, eval_finsetSum, hloc]
  apply sharp_loss (A:=h*weighted k n) (d:=n+1)
  · simp only [outer, eval_mul, eval_C, eval_prod, modulus, eval_pow, eval_sub, eval_X, zero_sub]
    refine mul_ne_zero (inv_ne_zero (prod_ne_zero_iff.mpr (fun v hv => pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_erase hv).symm))))
      (prod_ne_zero_iff.mpr (fun v hv => pow_ne_zero _ (neg_ne_zero.mpr ?_)))
    exact fun e => nonzero_grid _ _ (e ▸ mem_of_mem_erase hv)
  · exact div_ne_zero (neg_ne_zero.mpr hn) ha
  · exact grid_outer_valuation _ _ _ _ _ _ hc ht hne hi
  · rw [padicValRat.div (neg_ne_zero.mpr hn) ha, padicValRat.neg, hv, hvα]
    dsimp [N]; omega
  · intro j
    change (inverseJet localE (q node)).coeff j ∈ twoIntegral
    rw [← hr, coeff_map]
    exact (r.coeff j).property
  · exact hrec0

#print axioms grid_sharp_jet
#print axioms grid_outer_loss
end ModeCount.Hermite
