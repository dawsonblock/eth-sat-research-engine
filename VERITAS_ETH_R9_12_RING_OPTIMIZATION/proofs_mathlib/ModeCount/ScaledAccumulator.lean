import Mathlib

namespace ModeCount.ScaledAccumulator

abbrev Word (k : ℕ) := ZMod (2^k)

/-- An odd denominator works both in the rationals and in the residue ring. -/
def Rep (q : ℚ) (x : Word k) : Prop :=
  ∃ (n : ℤ) (d : ℕ), Odd d ∧ q*d=n ∧ x*d=n

private theorem unit_odd (d k : ℕ) (h : Odd d) : IsUnit (d : Word k) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_two_right.mpr h).pow_right k)

private theorem rep_unique {x y : Word k} {q : ℚ} (hx : Rep q x) (hy : Rep q y) : x=y := by
  obtain ⟨n,d,hd,a,b⟩ := hx
  obtain ⟨m,e,he,c,f⟩ := hy
  have cross : n*(e:ℤ)=m*d := by exact_mod_cast (show (n:ℚ)*e=m*d by rw [←a,←c]; ring)
  have hc : (n:Word k)*e=m*d := by exact_mod_cast congrArg (Int.castRingHom (Word k)) cross
  apply (unit_odd (d*e) k (hd.mul he)).mul_left_inj.mp
  push_cast
  calc x*((d:Word k)*e) = (n:Word k)*e := by rw [←mul_assoc,b]
       _ = m*d := hc
       _ = y*((d:Word k)*e) := by rw [mul_comm (d:Word k),←mul_assoc,f]

private theorem rep_add {x y : Word k} {q r : ℚ} (hx : Rep q x) (hy : Rep r y) :
    Rep (q+r) (x+y) := by
  obtain ⟨n,d,hd,a,b⟩ := hx
  obtain ⟨m,e,he,c,f⟩ := hy
  refine ⟨n*e+m*d,d*e,hd.mul he,?_,?_⟩
  · push_cast; rw [←a,←c]; ring
  · push_cast; rw [←b,←f]; ring

private def encode (n : ℤ) (d : ℕ) (k : ℕ) : Word k := n*(d:Word k)⁻¹

private theorem encode_rep (n : ℤ) (d k : ℕ) (h : Odd d) :
    Rep ((n:ℚ)/d) (encode n d k) := by
  have hd : d≠0 := by obtain ⟨j,hj⟩ := h; omega
  refine ⟨n,d,h,div_mul_cancel₀ _ (by exact_mod_cast hd),?_⟩
  rw [encode,mul_assoc,ZMod.inv_mul_of_unit _ (unit_odd d k h),mul_one]

structure Term where
  numerator : ℤ
  oddDen : ℕ
  loss : ℕ
  coordinate : ℕ
  odd : Odd oddDen

def Term.value (x : Term) : ℚ := (x.numerator*x.coordinate)/(2^x.loss*x.oddDen)

def Term.word (G p : ℕ) (x : Term) : Word (G+p) :=
  encode x.numerator x.oddDen (G+p) * 2^(G-x.loss) * x.coordinate

private theorem word_rep (x : Term) (h : x.loss≤G) :
    Rep (2^G*x.value) (x.word G p) := by
  obtain ⟨n,d,hd,a,b⟩ := encode_rep x.numerator x.oddDen (G+p) x.odd
  let z : ℕ := 2^(G-x.loss)*x.coordinate
  have eq : (2:ℚ)^G*x.value = ((x.numerator:ℚ)/x.oddDen)*z := by
    conv_lhs => rw [show G=x.loss+(G-x.loss) by omega]
    unfold Term.value
    dsimp [z]; push_cast; rw [pow_add]
    field_simp <;> ring
  rw [eq]
  refine ⟨n*z,d,hd,?_,?_⟩
  · push_cast; rw [←a]; ring
  · unfold Term.word; push_cast; rw [←b]; dsimp [z]; push_cast; ring

/-- Python accumulates each word in G+p bits, even for negative weights and
mixed odd denominators. The scaled sum is insensitive to the order. -/
theorem accumulated_rep (xs : List Term) (valid : ∀ x∈xs,x.loss≤G) :
    Rep (2^G*(xs.map Term.value).sum) ((xs.map (Term.word G p)).sum) := by
  induction xs with
  | nil => exact ⟨0,1,by decide,by simp,by simp⟩
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact rep_add (word_rep _ (valid x (by simp))) (ih (fun y hy => valid y (by simp [hy])))

/-- If the rational reconstruction has odd denominator, its residue can be
read by checking the low G bits and shifting. This is the decoding step of
ScaledAccumulator.result for arbitrary independently supplied coordinates. -/
theorem decode (xs : List Term) (valid : ∀ x∈xs,x.loss≤G) (n : ℤ) (d : ℕ)
    (odd : Odd d) (sumEq : (xs.map Term.value).sum=(n:ℚ)/d) :
    let total := ((xs.map (Term.word G p)).sum).val
    total % 2^G=0 ∧ total/2^G=(encode n d (G+p)).val % 2^p := by
  let v := encode n d (G+p)
  have rep := accumulated_rep (p:=p) xs valid
  rw [sumEq] at rep
  have high : Rep ((2:ℚ)^G*((n:ℚ)/d)) ((2:Word (G+p))^G*v) := by
    refine ⟨(2:ℤ)^G*n,d,odd,?_,?_⟩
    · push_cast
      rw [mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (show d≠0 by obtain ⟨j,hj⟩ := odd; omega))]
    · push_cast
      rw [mul_assoc]
      dsimp [v,encode]
      rw [mul_assoc,ZMod.inv_mul_of_unit _ (unit_odd d _ odd),mul_one]
  rw [rep_unique rep high]
  have val : ((2:Word (G+p))^G*v).val = 2^G*(v.val % 2^p) := by
    have castMul : ((2^G*v.val : ℕ) : Word (G+p)) = 2^G*v := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have modScale (x : ℕ) : (2^G*x) % 2^(G+p)=2^G*(x%2^p) := by
      rw [pow_add,Nat.mul_mod_mul_left]
    rw [←castMul,ZMod.val_natCast]
    exact modScale v.val
  dsimp only
  rw [val]
  simp [Nat.two_pow_pos,v]

/-- Readback equals direct rational reduction at the requested precision. -/
theorem decode_at_target (xs : List Term) (valid : ∀ x∈xs,x.loss≤G) (n : ℤ) (d : ℕ)
    (odd : Odd d) (sumEq : (xs.map Term.value).sum=(n:ℚ)/d) :
    let total := ((xs.map (Term.word G p)).sum).val
    total % 2^G=0 ∧ total/2^G=(encode n d p).val := by
  obtain ⟨low,out⟩ := decode (p:=p) xs valid n d odd sumEq
  refine ⟨low,out.trans ?_⟩
  let π : Word (G+p) →+* Word p :=
    ZMod.castHom (m:=2^p) (show 2^p ∣ 2^(G+p) by rw [pow_add]; exact dvd_mul_left _ _) _
  let v := encode n d (G+p)
  have high : v*d=(n:Word (G+p)) := by
    rw [show v=encode n d (G+p) by rfl,encode,mul_assoc,ZMod.inv_mul_of_unit _ (unit_odd d _ odd),mul_one]
  have base : π v=encode n d p := by
    apply (unit_odd d p odd).mul_left_inj.mp
    have h := congrArg π high
    simp only [map_mul,map_natCast,map_intCast] at h
    rw [h,encode,mul_assoc,ZMod.inv_mul_of_unit _ (unit_odd d _ odd),mul_one]
  have castV := congrArg π (ZMod.natCast_zmod_val v)
  rw [map_natCast,base] at castV
  simpa only [ZMod.val_natCast] using congrArg ZMod.val castV

end ModeCount.ScaledAccumulator
