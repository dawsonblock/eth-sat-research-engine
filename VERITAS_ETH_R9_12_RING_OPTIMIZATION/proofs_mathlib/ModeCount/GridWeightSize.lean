import ModeCount.WeightSize

namespace ModeCount.Hermite
open Finset

private theorem sumDen (s : Finset ℕ) (f : ℕ → ℚ) (D : ℕ)
    (h : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h a (by simp))
      (ih fun i hi => h i (mem_insert_of_mem hi)))

/-- Order q-1 suffices in every denominator exponent for a q-entry array. -/
theorem truncated_reciprocal_den (q D : ℕ) (pairs : List (ℚ × ℕ)) (state : ℕ → ℚ)
    (hd : ∀ j<q, (state j).den ∣ D) (positive : ∀ z∈pairs, 0<z.2) :
    ∀ j<q, (pairs.foldl (arrayStep q) state j).den ∣ D * denominatorBudget (q-1) pairs := by
  induction pairs generalizing D state with
  | nil => simpa [denominatorBudget] using hd
  | cons rm rs ih =>
    obtain ⟨r,m⟩ := rm
    cases m with
    | zero => have := positive (r,0) (by simp); omega
    | succ m =>
      have step (j : ℕ) (hj : j<q) :
          (arrayStep q state (r,m+1) j).den ∣ D * r.den^(q-1) := by
        rw [arrayStep_eq,factorStep,ite_eq_left hj]
        apply sumDen
        intro i hi
        have le := mem_range.mp hi
        rw [factorEntry_closed]
        apply (Rat.mul_den_dvd _ _).trans
        apply Nat.mul_dvd_mul (hd i (by omega))
        apply (Rat.mul_den_dvd _ _).trans
        simpa [Rat.den_pow] using pow_dvd_pow r.den (show j-i ≤ q-1 by omega)
      simpa [denominatorBudget,Nat.mul_assoc] using
        ih _ _ step (fun x hx => positive x (List.mem_cons_of_mem _ hx))

private def gridOuter (t : ℤ) (others : List (ℤ × ℕ)) : ℚ :=
  (others.map fun sm => (Rat.divInt (-sm.1) (t-sm.1))^sm.2).prod

private def ratios (alpha : ℕ) (t : ℤ) (others : List (ℤ × ℕ)) :=
  others.map fun sm => (Rat.divInt (alpha : ℤ) (t-sm.1), sm.2)

def gridProduct (q : ℕ) (t : ℤ) (others : List (ℤ × ℕ)) :=
  (others.map fun sm => (t-sm.1).natAbs^(sm.2+(q-1))).prod

private theorem ratio_den (a b : ℤ) : (Rat.divInt a b).den ∣ b.natAbs :=
  Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Rat.den_dvd a b))

private theorem grid_dvd (alpha q : ℕ) (t : ℤ) (others : List (ℤ × ℕ)) :
    (gridOuter t others).den * denominatorBudget (q-1) (ratios alpha t others) ∣
      gridProduct q t others := by
  induction others with
  | nil => simp [gridOuter,ratios,denominatorBudget,gridProduct]
  | cons sm rest ih =>
    let delta := t-sm.1
    let f := Rat.divInt (-sm.1) delta
    let r := Rat.divInt (alpha : ℤ) delta
    change (f^sm.2 * gridOuter t rest).den *
      (r.den^(q-1) * denominatorBudget (q-1) (ratios alpha t rest)) ∣
      delta.natAbs^(sm.2+(q-1)) * gridProduct q t rest
    apply (Nat.mul_dvd_mul (Rat.mul_den_dvd _ _) (dvd_refl _)).trans
    rw [Rat.den_pow, pow_add]
    rw [show f.den^sm.2 * (gridOuter t rest).den *
        (r.den^(q-1) * denominatorBudget (q-1) (ratios alpha t rest)) =
        (f.den^sm.2 * r.den^(q-1)) *
        ((gridOuter t rest).den * denominatorBudget (q-1) (ratios alpha t rest)) by ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (ratio_den _ _) _)
      (pow_dvd_pow_of_dvd (ratio_den _ _) _)) ih

/-- The executable rolling recurrence evaluated on the grid ratios. -/
def integerGridWeight (alpha q : ℕ) (t : ℤ) (others : List (ℤ × ℕ)) (j : ℕ) :=
  rollingWeight (gridOuter t others) (Rat.divInt (-t) (alpha : ℤ)) q
    ((ratios alpha t others).foldl (arrayStep q) (fun i => if i=0 then 1 else 0)) j

theorem grid_weight_den (alpha q : ℕ) (t : ℤ) (others : List (ℤ × ℕ))
    (positive : ∀ sm∈others, 0<sm.2) {j : ℕ} (hj : j<q) :
    (integerGridWeight alpha q t others j).den ∣ alpha^q * gridProduct q t others := by
  have pos : ∀ rm ∈ ratios alpha t others, 0 < rm.2 := by
    intro rm hm
    unfold ratios at hm
    obtain ⟨sm,hsm,rfl⟩ := List.mem_map.mp hm
    exact positive sm hsm
  have hd := truncated_reciprocal_den q 1 (ratios alpha t others) (fun i => if i=0 then 1 else 0)
    (by intro i _; by_cases hi : i=0 <;> simp [hi]) pos
  simp only [one_mul] at hd
  apply (rolling_denominator _ _ _ _ _ hd j hj).trans
  rw [Nat.mul_comm (alpha^q)]
  exact Nat.mul_dvd_mul (grid_dvd _ _ _ _) (pow_dvd_pow_of_dvd (by
    simpa using ratio_den (-t) (alpha : ℤ)) q)

/-- All grid differences and alpha are bounded by 2^(a+1). The resulting
exponent is a bit-width bound up to one bit for the leading one. -/
theorem grid_den_size (a q M : ℕ) (t : ℤ) (others : List (ℤ × ℕ))
    (degree : q ≤ 4*M) (nodes : others.length ≤ 2^(a+1))
    (bounds : ∀ sm∈others, (t-sm.1).natAbs ≤ 2^(a+1) ∧ sm.2 ≤ 4*M) :
    (2^(a+1))^q * gridProduct q t others ≤
      2^((a+1)*(4*M + 8*M*2^(a+1))) := by
  have productBound : gridProduct q t others ≤ (2^(a+1))^(8*M*others.length) := by
    induction others with
    | nil => simp [gridProduct]
    | cons sm rs ih =>
      have hb := bounds sm List.mem_cons_self
      have next := ih (by simp only [List.length_cons] at nodes; omega) (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
      have factor := (Nat.pow_le_pow_left hb.1 (sm.2+(q-1))).trans
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) (show sm.2+(q-1) ≤ 8*M by omega))
      change (t-sm.1).natAbs^(sm.2+(q-1)) * gridProduct q t rs ≤ _
      rw [List.length_cons,Nat.mul_succ,add_comm (8*M*rs.length),pow_add (2^(a+1))]
      exact Nat.mul_le_mul factor next
  rw [pow_mul]
  apply (Nat.mul_le_mul_left _ productBound).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.add_le_add degree (Nat.mul_le_mul_left _ nodes))

private theorem ratio_abs (a b : ℤ) : |Rat.divInt a b| ≤ (a.natAbs : ℚ) := by
  rw [Rat.divInt_eq_div,abs_div]
  have ha : |(a:ℚ)| = (a.natAbs:ℚ) := by simp
  rw [ha]
  by_cases hb : b=0
  · simp [hb]
  · have one : (1:ℚ) ≤ |(b:ℚ)| := by
      have h : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
      simpa using (show (1:ℚ) ≤ b.natAbs by exact_mod_cast h)
    apply (div_le_iff₀ (by linarith)).mpr
    simpa using mul_le_mul_of_nonneg_left one (show (0:ℚ) ≤ a.natAbs by positivity)

/-- Magnitude accumulated across the other nodes by the outer factor and
the reciprocal convolution. Taking logs turns each product into an additive budget. -/
private theorem grid_magnitude (alpha q M : ℕ) (t : ℤ) (others : List (ℤ × ℕ))
    (degree : q≤4*M) (bounds : ∀ sm∈others, sm.1.natAbs≤alpha ∧ sm.2≤4*M)
    (B : ℚ) (two : 2≤B) (diam : 1+(alpha:ℚ)≤B) :
    |gridOuter t others| *
      (((ratios alpha t others).map fun rm => magnitudeBudget q rm.1 rm.2).prod) ≤
      B^(20*M*others.length) := by
  have one : 1≤B := by linarith
  induction others with
  | nil => simp [gridOuter,ratios]
  | cons sm rs ih =>
    have h := bounds sm List.mem_cons_self
    have next := ih (fun z hz => bounds z (List.mem_cons_of_mem _ hz))
    let f := Rat.divInt (-sm.1) (t-sm.1)
    let r := Rat.divInt (alpha : ℤ) (t-sm.1)
    have fsmall : |f| ≤ B := by
      have z := ratio_abs (-sm.1) (t-sm.1)
      simp only [Int.natAbs_neg] at z
      have := (show (sm.1.natAbs:ℚ) ≤ alpha by exact_mod_cast h.1)
      dsimp [f]; linarith
    have rsmall : 1+|r| ≤ B := by
      have z := ratio_abs (alpha : ℤ) (t-sm.1)
      simp only [Int.natAbs_natCast] at z
      dsimp [r]; linarith
    have fbound : |f|^sm.2 ≤ B^(4*M) :=
      (pow_le_pow_left₀ (abs_nonneg _) fsmall _).trans (pow_le_pow_right₀ one h.2)
    have qbound : (q:ℚ) ≤ B^(4*M) := by
      have z : q ≤ 2^(4*M) := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) degree)
      exact (show (q:ℚ) ≤ (2:ℚ)^(4*M) by exact_mod_cast z).trans (pow_le_pow_left₀ (by norm_num) two _)
    have mid : (2:ℚ)^(sm.2+q) ≤ B^(8*M) := (pow_le_pow_left₀ (by norm_num) two _).trans
      (pow_le_pow_right₀ one (by omega))
    have last : (1+|r|)^q ≤ B^(4*M) := (pow_le_pow_left₀ (by positivity) rsmall _).trans
      (pow_le_pow_right₀ one degree)
    have factor : |f|^sm.2 * magnitudeBudget q r sm.2 ≤ B^(20*M) := by
      calc _ ≤ B^(4*M) * (B^(4*M)*B^(8*M)*B^(4*M)) := by
                  dsimp [magnitudeBudget]; gcongr
           _ = _ := by simp only [←pow_add]; congr 1; omega
    change |f^sm.2 * gridOuter t rs| * (magnitudeBudget q r sm.2 * _) ≤ _
    rw [abs_mul,abs_pow,List.length_cons,Nat.mul_succ,add_comm (20*M*rs.length),pow_add B]
    let tail := ((ratios alpha t rs).map fun rm => magnitudeBudget q rm.1 rm.2).prod
    change (|f|^sm.2 * |gridOuter t rs|) * (magnitudeBudget q r sm.2 * tail) ≤ _
    have ht : 0 ≤ tail := by
      apply List.prod_nonneg
      intro y hy; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      unfold magnitudeBudget; positivity
    calc _ = (|f|^sm.2 * magnitudeBudget q r sm.2) * (|gridOuter t rs| * tail) := by ac_rfl
         _ ≤ _ := mul_le_mul factor next (mul_nonneg (abs_nonneg _) ht) (by positivity)

/-- Bound both reduced integer widths on the residue grid. The exponents
are polynomial in M, a and the grid width. Parts of intermediate rational
arithmetic inside the language runtime require additional cost analysis. -/
theorem grid_weight_widths (a q M : ℕ) (t : ℤ) (others : List (ℤ × ℕ))
    (degree : q ≤ 4*M) (nodes : others.length ≤ 2^(a+1)) (target : t.natAbs≤2^(a+1))
    (bounds : ∀ sm∈others, sm.1≠t ∧ sm.1.natAbs≤2^(a+1) ∧
      (t-sm.1).natAbs ≤ 2^(a+1) ∧ 0<sm.2 ∧ sm.2≤4*M) {j : ℕ} (hj : j<q) :
    let denBits := (a+1)*(4*M+8*M*2^(a+1))
    let magBits := (a+2)*(20*M*2^(a+1)+4*M)
    let w := integerGridWeight (2^(a+1)) q t others j
    w.den ≤ 2^denBits ∧ w.num.natAbs ≤ 2^(magBits+denBits) := by
  dsimp only
  let alpha : ℕ := 2^(a+1)
  let B : ℚ := 2^(a+2)
  have two : 2≤B := by dsimp [B]; exact le_self_pow₀ (by norm_num) (by omega)
  have diam : 1+(alpha:ℚ) ≤ B := by
    simp only [alpha,B,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℚ) (a+1)]
    linarith [one_le_pow₀ (by norm_num : 1≤(2:ℚ)) (n:=a+1)]
  have positive : ∀ rm ∈ ratios alpha t others, 0<rm.2 := by
    intro rm hm; unfold ratios at hm
    obtain ⟨sm,hsm,rfl⟩ := List.mem_map.mp hm
    exact (bounds sm hsm).2.2.2.1
  let pairs := ratios alpha t others
  let seed := fun i : ℕ => if i=0 then (1:ℚ) else 0
  have mag := array_magnitude_bound q pairs seed 1
    (by intro i _; by_cases hi : i=0 <;> simp [seed,hi]) positive
  simp only [one_mul] at mag
  have combined := grid_magnitude alpha q M t others degree
    (fun sm h => ⟨(bounds sm h).2.1,(bounds sm h).2.2.2.2⟩) B two diam
  let x := Rat.divInt (-t) (alpha : ℤ)
  have xBound : 1+|x| ≤ B := by
    have h := ratio_abs (-t) (alpha : ℤ)
    simp only [Int.natAbs_neg] at h
    have targetQ : (t.natAbs:ℚ) ≤ alpha := by exact_mod_cast target
    dsimp [x]; linarith
  let w := integerGridWeight alpha q t others j
  have wm : |w| ≤ 2^((a+2)*(20*M*2^(a+1)+4*M)) := by
    have roll := rolling_magnitude (gridOuter t others) x q (pairs.foldl (arrayStep q) seed) _
      ((abs_nonneg _).trans (mag 0 (by omega))) mag j hj
    change |rollingWeight (gridOuter t others) x q (pairs.foldl (arrayStep q) seed) j| ≤ _
    apply roll.trans
    rw [pow_mul]
    change _ ≤ B^(20*M*2^(a+1)+4*M)
    rw [pow_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact combined.trans (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ nodes))
    · exact (pow_le_pow_left₀ (by positivity) xBound _).trans (pow_le_pow_right₀ (by linarith) degree)
  have hd := grid_weight_den alpha q t others (fun z hz => (bounds z hz).2.2.2.1) hj
  have denPos : 0<gridProduct q t others := by
    unfold gridProduct
    apply List.prod_pos
    intro v hv
    obtain ⟨sm,hm,rfl⟩ := List.mem_map.mp hv
    exact pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr (bounds sm hm).1.symm)) _
  have cap := grid_den_size a q M t others degree nodes
    (fun sm h => ⟨(bounds sm h).2.2.1,(bounds sm h).2.2.2.2⟩)
  have den : w.den ≤ 2^((a+1)*(4*M+8*M*2^(a+1))) :=
    (Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.two_pow_pos _) _) denPos) hd).trans cap
  refine ⟨den,?_⟩
  have num := numerator_bound w w.den w.den_pos _ (dvd_refl _) wm
  have denQ : (w.den:ℚ) ≤ (2:ℚ)^((a+1)*(4*M+8*M*2^(a+1))) := by exact_mod_cast den
  have bound := num.trans (mul_le_mul_of_nonneg_left denQ (by positivity))
  rw [←pow_add] at bound
  change w.num.natAbs ≤ _
  exact_mod_cast (show (w.num.natAbs:ℚ) ≤
    (2:ℚ)^((a+2)*(20*M*2^(a+1)+4*M)+(a+1)*(4*M+8*M*2^(a+1))) by simpa using bound)

end ModeCount.Hermite
