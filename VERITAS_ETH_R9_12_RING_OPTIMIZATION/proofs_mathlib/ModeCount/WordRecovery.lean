import ModeCount.ParentFromChildren
import ModeCount.ScaledAccumulator
import ModeCount.PythonRecoveryWord
import ModeCount.ReciprocalWeights

namespace ModeCount.Creation
open Polynomial Hermite Finset ScaledAccumulator
open scoped Classical Polynomial

/-- Split the reduced rational denominator exactly as the coordinate accumulator
does when it isolates the trailing zero bits. -/
def makeTerm (w : ℚ) (c : ℕ) : Term where
  numerator := w.num
  oddDen := ordCompl[2] w.den
  loss := w.den.factorization 2
  coordinate := c
  odd := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two w.den_ne_zero)

theorem makeTerm_value (w : ℚ) (c : ℕ) : (makeTerm w c).value = c*w := by
  have h : (2:ℚ)^(w.den.factorization 2) * (ordCompl[2] w.den : ℕ) = w.den := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self w.den 2
  unfold Term.value makeTerm
  dsimp only
  rw [h, mul_comm (w.num : ℚ), mul_div_assoc, w.num_div_den]

/-- The executable takes min(multiplicity, degree+1) weights. Every active jet
fits in the Newton polynomial array on the prescribed schedule. -/
theorem taper_fits (M a u : ℕ) (hu : 0<u) (ha : u≤a) (hm : u≤M) (t : ℚ) :
    taper u (height M u) t ≤ M*(2^(a+1)-1)+1 := by
  change height M u * (u-_) ≤ _
  have cap : height M u * u ≤ 3*M+u-1 := Nat.div_mul_le_self _ _
  have take := Nat.mul_le_mul_left (height M u) (Nat.sub_le u (padicValRat 2 t).toNat)
  by_cases one : a=1
  · subst a
    have : u=1 := by omega
    subst u
    norm_num [height] at *
    omega
  · have big : 2^3 ≤ 2^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have mul := Nat.mul_le_mul_left M (show 4 ≤ 2^(a+1)-1 by omega)
    omega

noncomputable def computedWeight (a u h : ℕ) (t : ℚ) (j : ℕ) :=
  loopWeight (grid (a+1) (2^a)) (taper u h) t (2^(a+1)) j

theorem computedWeight_eq (a u h : ℕ) (t : ℚ) (j : ℕ) (hj : j<taper u h t) :
    computedWeight a u h t j = gridWeight a u h t j :=
  loopWeight_eq _ _ _ _ _ hj

noncomputable def recoveryTerms {F : twoIntegral[X]} (monic : F.Monic) (ell M a u p : ℕ)
    (polys : ∀ t ∈ grid (a+1) (2^a), 0<taper u (height M u) t →
      (Working F ell (nodePrecision M a u p t))[X]) (v b : ℕ) : List Term :=
  (grid (a+1) (2^a)).toList.flatMap fun t =>
    (range (taper u (height M u) t)).toList.map fun j =>
      let c := if ht : t ∈ grid (a+1) (2^a) then
        if ha : 0<taper u (height M u) t then
          (canonicalWord _ (coordinate (ell := ell) (monic.map (reduceScalar _))
            ((polys t ht ha).coeff j) v b)).val
        else 0 else 0
      makeTerm (computedWeight a u (height M u) t j) c

theorem recoveryTerms_sum {F : twoIntegral[X]} (monic : F.Monic) (ell M a u p : ℕ)
    (polys : ∀ t ∈ grid (a+1) (2^a), 0<taper u (height M u) t →
      (Working F ell (nodePrecision M a u p t))[X]) (v b : ℕ) :
    ((recoveryTerms monic ell M a u p polys v b).map Term.value).sum =
      combine monic ell M a u p polys v b := by
  classical
  have flat {A : Type} (ts : List A) (f : A → List ℚ) :
      (ts.flatMap f).sum = (ts.map (fun t => (f t).sum)).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [ih]
  unfold recoveryTerms combine
  simp only [List.map_flatMap, Function.comp_def, List.map_map, makeTerm_value,
    flat, sum_map_toList]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro j hj
  have ha := Nat.zero_lt_of_lt (mem_range.mp hj)
  rw [computedWeight_eq _ _ _ _ _ (mem_range.mp hj)]
  simp only [dif_pos ht, dif_pos ha, liftScalar]
  push_cast
  rfl

/-- Maximum over the valuation levels alone, computed before sampling. -/
def recoveryGuard (M a u : ℕ) := (range u).sup (levelLoss a u (height M u))

private theorem loss_le_of_integral (w : ℚ) (G : ℕ) (hw : (2:ℚ)^G*w ∈ twoIntegral) :
    w.den.factorization 2 ≤ G := by
  rw [Nat.factorization_def _ Nat.prime_two]
  by_cases hz : w=0
  · simp [hz]
  have hv : (0:ℤ) ≤ padicValRat 2 ((2:ℚ)^G*w) := hw
  rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) hz, padicValRat.pow,
      show padicValRat 2 2 = 1 from padicValRat.self (by decide), mul_one, padicValRat_def] at hv
  rcases Rat.num_or_den_zero_padicVal w Nat.prime_two with h | h <;> omega

/-- The final supplied coefficient attains the exact loss. This discharges the
runtime equality check as well as the upper bound on preceding coefficients. -/
theorem last_weight_loss (M a u : ℕ) (ha : u≤a) (hm : u≤M) (t : ℚ)
    (ht : t ∈ grid (a+1) (2^a)) (active : 0 < taper u (height M u) t) :
    let w := gridWeight a u (height M u) t (taper u (height M u) t-1)
    w.den.factorization 2 = levelLoss a u (height M u) (padicValRat 2 t).toNat := by
  let w := gridWeight a u (height M u) t (taper u (height M u) t-1)
  let g := levelLoss a u (height M u) (padicValRat 2 t).toNat
  have hv : padicValRat 2 w = -(g:ℤ) := (level_weight_spec a u M ha hm t ht 0 active).2.2.2
  change w.den.factorization 2 = g
  rw [Nat.factorization_def _ Nat.prime_two]
  rw [padicValRat_def] at hv
  rcases Rat.num_or_den_zero_padicVal w Nat.prime_two with h | h <;> omega

theorem recoveryGuard_valid {F : twoIntegral[X]} (monic : F.Monic) (ell M a u p : ℕ)
    (hu : u≤a) (hM : u≤M)
    (polys : ∀ t ∈ grid (a+1) (2^a), 0<taper u (height M u) t →
      (Working F ell (nodePrecision M a u p t))[X]) (v b : ℕ) :
    ∀ x ∈ recoveryTerms monic ell M a u p polys v b, x.loss ≤ recoveryGuard M a u := by
  intro x hx
  obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have node := Finset.mem_toList.mp ht
  have order := Finset.mem_range.mp (Finset.mem_toList.mp hj)
  obtain ⟨hw,hi,_⟩ := level_weight_spec a u M hu hM t node j order
  change (computedWeight a u (height M u) t j).den.factorization 2 ≤ _
  rw [computedWeight_eq _ _ _ _ _ order]
  exact (loss_le_of_integral _ _ hw).trans (le_sup (f:=levelLoss a u (height M u)) (mem_range.mpr hi))

/-- Reduce each addition immediately, as in the inner coordinate loop. -/
def scaleWord (G p : ℕ) (x : Term) : Word (G+p) :=
  x.numerator * (x.oddDen : Word (G+p))⁻¹ * 2^(G-x.loss)

def wordTotal (G p : ℕ) (xs : List Term) : ℕ :=
  xs.foldl (fun v x => PythonRecoveryWord.update v (scaleWord G p x).val x.coordinate (2^(G+p)-1)) 0

theorem wordTotal_eq (G p : ℕ) (xs : List Term) :
    wordTotal G p xs = ((xs.map (Term.word G p)).sum).val := by
  let step := fun v x => PythonRecoveryWord.update v (scaleWord G p x).val x.coordinate (2^(G+p)-1)
  have add (v : Word (G+p)) (x : Term) : step v.val x = (v+x.word G p).val := by
    change PythonRecoveryWord.update _ _ _ _ = (v+scaleWord G p x * x.coordinate).val
    simp only [PythonRecoveryWord.update, Nat.and_two_pow_sub_one_eq_mod,
      ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.add_mod_mod]
  have loop (ts : List Term) (v : Word (G+p)) :
      ts.foldl step v.val = (v + (ts.map (Term.word G p)).sum).val := by
    induction ts generalizing v with
    | nil => simp
    | cons x ts ih => rw [List.foldl_cons, add, ih, List.map_cons, List.sum_cons, add_assoc]
  simpa [wordTotal,step] using loop xs 0

theorem wordTotal_bound (G p : ℕ) (xs : List Term) : wordTotal G p xs < 2^(G+p) := by
  rw [wordTotal_eq]
  exact ZMod.val_lt _

/-- Read the upper bits of the streamed, masked word. -/
def readWord (xs : List Term) (G p : ℕ) : ℕ := PythonRecoveryWord.read (wordTotal G p xs) G

/-- The guard bits vanish and the shifted word is the canonical residue of the
parent, even if independent jet lifts introduce a nonzero rational error. -/
theorem readWord_correct (xs : List Term) (G p : ℕ) (valid : ∀ x∈xs, x.loss≤G)
    (parent : twoIntegral)
    (err : ∃ e ∈ twoIntegral, (xs.map Term.value).sum-parent.val = (2:ℚ)^p*e) :
    PythonRecoveryWord.low (wordTotal G p xs) (2^G-1) = 0 ∧
      readWord xs G p = (canonicalWord p (reduceScalar p parent)).val := by
  obtain ⟨e,he,h⟩ := err
  let s : twoIntegral := 2^p * ⟨e,he⟩ + parent
  have eq : (xs.map Term.value).sum = s.val := by
    change _ = (2:ℚ)^p*e+parent.val; linarith
  have quo : reduceScalar p s = reduceScalar p parent := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    exact Ideal.mem_span_singleton.mpr ⟨⟨e,he⟩,add_sub_cancel_right _ _⟩
  have odd := odd_denominator s
  obtain ⟨low,out⟩ := decode_at_target (p:=p) xs valid s.val.num s.val.den odd
    (eq.trans s.val.num_div_den.symm)
  rw [readWord, wordTotal_eq, PythonRecoveryWord.read, PythonRecoveryWord.low,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  refine ⟨low, out.trans ?_⟩
  let w : Word p := s.val.num * (s.val.den : Word p)⁻¹
  change w.val = _
  have rep : reduceScalar p (w.val : twoIntegral) = reduceScalar p s := by
    apply zmod_represents p (w.val:ℤ) s.val.num (s.val.den:ℤ) (by exact_mod_cast odd) s
    · simpa using s.val.num_div_den.symm
    · push_cast
      rw [ZMod.natCast_zmod_val]
      unfold w
      rw [mul_assoc,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr
        ((Nat.coprime_two_right.mpr odd).pow_right p)), mul_one]
  rw [← quo, ← rep, canonicalWord_read]

end ModeCount.Creation
