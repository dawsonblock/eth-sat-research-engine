import ModeCount.RabinWord

namespace ModeCount.FieldInverse
open BinaryPolynomial Polynomial
open scoped Polynomial

/-- Success semantics of the square-and-multiply loop in gf2.pow_mod. -/
def powerSteps (f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, z => z
  | k+1, a, n, z => if n=0 then z else
      powerSteps f k (mulMod a a f) (n >>> 1) (if n.testBit 0 then mulMod z a f else z)

noncomputable def value (f a : ℕ) := AdjoinRoot.mk (decode f) (decode a)

private theorem value_mulMod (f a b : ℕ) (hf : f ≠ 0) :
    value f (mulMod a b f)=value f a*value f b := by
  unfold value
  rw [mulMod_spec _ _ _ hf,←AdjoinRoot.modByMonicHom_mk (monic hf),AdjoinRoot.mk_leftInverse, map_mul]

theorem power_correct (f k a n z : ℕ) (hf : f ≠ 0) (enough : n.size ≤ k) :
    value f (powerSteps f k a n z)=value f z*(value f a)^n := by
  induction k generalizing a n z with
  | zero =>
    have := Nat.size_le.mp enough
    have e : n=0 := by simp at this; omega
    simp [powerSteps,e]
  | succ k ih =>
    rw [powerSteps]
    split
    · rename_i e; simp [e]
    · rename_i nz
      rw [ih _ _ _ (by have := shr_size nz; omega),value_mulMod _ _ _ hf,Nat.shiftRight_eq_div_pow]
      cases b : n.testBit 0
      · have low : n%2=0 := by simp at b; omega
        have split : 2*(n/2)=n := by omega
        simp [←pow_two,←pow_mul,split]
      · have low : n%2=1 := by simpa using b
        have split : 2*(n/2)+1=n := by omega
        simp only [if_true,value_mulMod _ _ _ hf,pow_one,←pow_two,←pow_mul]
        conv_rhs => rw [←split,pow_succ]
        ring

/-- The computed residue inverse used before precision doubling. -/
theorem seed_inverse (f a : ℕ) (hf : f ≠ 0) (irr : Irreducible (decode f))
    (ha : a ≠ 0) (small : a.size < f.size) :
    value f a * value f (powerSteps f (2^(decode f).natDegree-2).size a
      (2^(decode f).natDegree-2) 1)=1 := by
  classical
  let K := AdjoinRoot (decode f)
  letI : Fact (Irreducible (decode f)) := ⟨irr⟩
  let e := (AdjoinRoot.powerBasisAux' (monic hf)).equivFun.toEquiv
  letI : Fintype K := Fintype.ofEquiv _ e.symm
  have card : Fintype.card K = 2^(decode f).natDegree := by
    simpa using Fintype.card_congr e
  have nonzero : value f a ≠ 0 := by
    apply (AdjoinRoot.mk_eq_zero.not).mpr
    apply (monic hf).not_dvd_of_natDegree_lt (monic ha).ne_zero
    rw [natDegree ha,natDegree hf]
    rw [wordSize ha,wordSize hf] at small
    omega
  rw [power_correct _ _ _ _ _ hf le_rfl]
  have v1 : value f 1=1 := by simp [value]
  rw [v1,one_mul,mul_comm,←pow_succ,←card]
  have big := Fintype.one_lt_card (α:=K)
  rw [show Fintype.card K-2+1=Fintype.card K-1 by omega]
  exact FiniteField.pow_card_sub_one_eq_one _ nonzero

section Newton
variable {R : Type*} [CommRing R]

/-- Each precision may choose its own representative of a residue. -/
def lift (P : ℕ) (round : ℕ → R → R) (a : R) : ℕ → ℕ → R → R
  | 0, _, y => y
  | k+1, p, y => if p<P then
      let q := min (2*p) P
      lift P round a k q (round q (y*(2-a*y))) else y

theorem lift_precision (P : ℕ) (round : ℕ → R → R)
    (rep : ∀ q x, (2:R)^q ∣ x-round q x) (a y : R) (p k : ℕ) (positive : 0<p)
    (enough : P ≤ p+k) (init : (2:R)^p ∣ 1-a*y) :
    (2:R)^P ∣ 1-a*lift P round a k p y := by
  induction k generalizing p y with
  | zero => exact (pow_dvd_pow _ (by omega : P≤p)).trans init
  | succ k ih =>
    rw [lift]
    split
    · rename_i active
      let q := min (2*p) P
      have qpos : 0<q := by dsimp [q]; omega
      apply ih _ q qpos (by dsimp [q]; omega)
      let z := y*(2-a*y)
      have sq : (2:R)^(2*p) ∣ 1-a*z := by
        rw [show 1-a*z=(1-a*y)^2 by dsimp [z]; ring,pow_mul']
        exact pow_dvd_pow_of_dvd init 2
      have old := (pow_dvd_pow (2:R) (min_le_left (2*p) P)).trans sq
      have err := dvd_mul_of_dvd_right (rep q z) a
      convert dvd_add old err using 1 <;> ring
    · rename_i done; exact (pow_dvd_pow _ (by omega : P≤p)).trans init

end Newton
/-- Canonical reduction of every integral power-basis coefficient. -/
noncomputable def round (F : ℤ[X]) (hm : F.Monic) (q : ℕ) (x : AdjoinRoot F) :=
  let basis := (AdjoinRoot.powerBasisAux' hm).equivFun
  basis.symm (fun i => basis x i % (2^q))

theorem round_precision (F : ℤ[X]) (hm : F.Monic) (q : ℕ) (x : AdjoinRoot F) :
    (2:AdjoinRoot F)^q ∣ x-round F hm q x := by
  let basis := (AdjoinRoot.powerBasisAux' hm).equivFun
  let z := basis.symm (fun i => basis x i / (2^q))
  refine ⟨z,?_⟩
  have scale : (2:AdjoinRoot F)^q*z=((2:ℤ)^q) • z := by simp [zsmul_eq_mul]
  rw [scale]
  apply basis.injective
  ext i
  simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply]
  change basis x i - basis (basis.symm _) i = (2:ℤ)^q * basis (basis.symm _) i
  simp only [LinearEquiv.apply_symm_apply]
  linarith [Int.emod_add_mul_ediv (basis x i) (2^q)]

noncomputable def wordLift (a : ℕ) : ℤ[X] :=
  ofFn a.size fun i => if a.testBit i then 1 else 0

theorem wordLift_mod (a : ℕ) : (wordLift a).map Creation.modTwo=decode a := by
  ext j
  rw [coeff_map,coeff]
  by_cases h : j<a.size
  · rw [wordLift,ofFn_coeff_eq_val_of_lt _ h]
    cases a.testBit j <;> simp
  · rw [wordLift,ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h),map_zero]
    rw [Nat.testBit_lt_two_pow ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))]
    rfl

private theorem even_error (F A B : ℤ[X])
    (good : F.map Creation.modTwo ∣ (1-A*B).map Creation.modTwo) :
    (2 : AdjoinRoot F) ∣ 1-AdjoinRoot.mk F A*AdjoinRoot.mk F B := by
  obtain ⟨s,hs⟩ := good
  obtain ⟨S,rfl⟩ := Polynomial.map_surjective Creation.modTwo ZMod.intCast_surjective s
  let err := (1-A*B)-F*S
  have zero : err.map Creation.modTwo=0 := by simp [err,hs]
  have dv : C (2:ℤ) ∣ err := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    have eq := congrArg (fun q : (ZMod 2)[X] => q.coeff j) zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa [Creation.modTwo] using eq)
  have mapped := map_dvd (AdjoinRoot.mk F) dv
  rw [show (AdjoinRoot.mk F) (C (2:ℤ))=2 by rw [Polynomial.C_ofNat,map_ofNat]] at mapped
  simpa [err,AdjoinRoot.mk_self] using mapped

/-- The residue exponent and every finite-precision Newton step compose in the
integral extension. Reduction to precision P therefore returns a true inverse. -/
theorem inverse_precision (F A : ℤ[X]) (hm : F.Monic) (f a P : ℕ)
    (hf : f ≠ 0) (ir : Irreducible (decode f)) (ha : a ≠ 0) (small : a.size < f.size)
    (modulus : F.map Creation.modTwo=decode f) (parity : A.map Creation.modTwo=decode a) :
    let bits := powerSteps f (2^(decode f).natDegree-2).size a (2^(decode f).natDegree-2) 1
    let x := AdjoinRoot.mk F A
    let start := AdjoinRoot.mk F (wordLift bits)
    (2:AdjoinRoot F)^P ∣ 1-x*lift P (round F hm) x P 1 start := by
  dsimp only
  apply lift_precision _ _ (round_precision F hm) _ _ _ _ (by decide) (by omega)
  rw [pow_one]
  apply even_error
  apply AdjoinRoot.mk_eq_zero.mp
  rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,modulus,parity,wordLift_mod,
    map_sub,map_one,map_mul]
  exact sub_eq_zero.mpr (seed_inverse f a hf ir ha small).symm

/-- At the requested quotient precision the verifier's final scalar product
is one, including non-power-of-two target precisions. -/
theorem inverse_unit (F A : ℤ[X]) (hm : F.Monic) (f a P : ℕ)
    (hf : f ≠ 0) (ir : Irreducible (decode f)) (ha : a ≠ 0) (small : a.size < f.size)
    (modulus : F.map Creation.modTwo=decode f) (parity : A.map Creation.modTwo=decode a) :
    let red := Int.castRingHom (ZMod (2^P))
    let φ := AdjoinRoot.map red F (F.map red) dvd_rfl
    let bits := powerSteps f (2^(decode f).natDegree-2).size a (2^(decode f).natDegree-2) 1
    let x := AdjoinRoot.mk F A
    let start := AdjoinRoot.mk F (wordLift bits)
    φ x * φ (lift P (round F hm) x P 1 start) = 1 := by
  dsimp only
  let red := Int.castRingHom (ZMod (2^P))
  let φ := AdjoinRoot.map red F (F.map red) dvd_rfl
  have nil : (2 : AdjoinRoot (F.map red))^P=0 := by
    have h : (2:ZMod (2^P))^P=0 := by
      rw [show (2:ZMod (2^P))^P=((2^P:ℕ):ZMod (2^P)) by push_cast; rfl,ZMod.natCast_self]
    simpa only [map_pow,map_ofNat,map_zero] using congrArg (AdjoinRoot.of (F.map red)) h
  have h := map_dvd φ (inverse_precision F A hm f a P hf ir ha small modulus parity)
  simp only [map_pow,map_ofNat,nil,zero_dvd_iff,map_sub,map_one,map_mul,sub_eq_zero] at h
  exact h.symm

end ModeCount.FieldInverse
