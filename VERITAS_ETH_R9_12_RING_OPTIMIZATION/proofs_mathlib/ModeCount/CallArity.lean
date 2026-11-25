import ModeCount.PrescribedSchedule

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet RawLayout Real
open scoped Classical Polynomial

private theorem grid_index_val (a : ℕ) (t : ℚ) (ht : t∈grid (a+1) (2^a)) :
    val2 (signedNode (2^a) (nodeIndex a t)) = (padicValRat 2 t).toNat := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp ht
  have idx : nodeIndex a (point (2^a) n)=n := by
    simp only [nodeIndex,point,Int.floor_intCast,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel,Int.toNat_natCast]
  rw [idx]
  change val2 _=(padicValRat 2 ((signedNode (2^a) n : ℤ):ℚ)).toNat
  rw [padicValRat.of_int]
  simp [val2,padicValInt,Nat.factorization_def _ Nat.prime_two]

variable {ell lam : ℕ} {f : ℤ[X]} (mf : f.Monic) (pos : 0<f.natDegree)
  (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree=4*lam) (hell : 0<ell)
  {T : Input (integralPolynomial f) ell} (R : Request T (4*lam))

/-- Child calls indexed by the Hermite node, Newton point, retained vector
and group in the numerical algorithm. Each Newton point is sampled once.
This count concerns contraction requests, excluding local ring operations. -/
noncomputable def Active.childCalls {F : twoIntegral[X]} {l} {U : Input F l} (D : Active U) : ℕ :=
  ∑ t : ↥(grid (D.a+1) (2^D.a)),
    if ha : 0<taper D.u (height U.wires D.u) t.val then
      let N := D.layout t.val t.property ha
      N.points.length * (retained (rowGroup U.graph N.groups) (columnGroup U.graph N.groups)
        D.packet (fun e => (D.slot e).val) N.i (nodePrecision U.wires D.a D.u U.p t.val) N.weight).card * 64
    else 0

theorem reachable_child_calls (C : ℕ) (hc : 1≤C) :
    ∃ limit : ℕ, ∀ lam ≥ limit, ∀ {ell s : ℕ} {f : ℤ[X]} (mf : f.Monic) (pos : 0<f.natDegree)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree=4*lam) (hell : 0<ell)
    {T : Input (integralPolynomial f) ell} (R : Request T (4*lam))
    (ra : R.a=aSched lam T.depth) (ru : R.u=uSched lam T.depth)
    (reach : Reachable C s lam T) (hs : 0<s) (active : leafLimit s lam<T.wires) (hlam : 0<lam),
    ((compileRequest mf pos irr degree hell R).childCalls : ℝ) ≤
      (2^(R.a+1) : ℕ) * ((T.wires*(2^(R.a+1)-1)+1 : ℕ) : ℝ) * 64 *
      exp (128*π*√34*T.wires/√R.u) := by
  obtain ⟨cutoff,count⟩ := reachable_retained C hc
  refine ⟨cutoff,?_⟩
  intro lam hl ell s f mf pos irr degree hell T R ra ru reach hs active hlam
  let D := compileRequest mf pos irr degree hell R
  let gridSet := grid (R.a+1) (2^R.a)
  let Q := T.wires*(2^(R.a+1)-1)+1
  let B := exp (128*π*√34*T.wires/√R.u)
  have hact : s ≤ T.wires*lam.sqrt := by
    have hlt := (Nat.div_lt_iff_lt_mul (Nat.sqrt_pos.mpr hlam)).mp active
    omega
  have epos := R.positive.trans_le R.size
  haveI : Nonempty T.E := Fintype.card_pos_iff.mp epos
  have ppos : 0<Fintype.card D.P := Fintype.card_pos_iff.mpr
    (Nonempty.map D.packet (inferInstance : Nonempty T.E))
  unfold Active.childCalls
  push_cast
  trans ∑ _t : ↥gridSet, (Q:ℝ)*B*64
  · apply sum_le_sum
    intro t ht
    split_ifs with ha
    · let N := D.layout t.val t.property ha
      have points : N.points.length=Q := workingGrid_length _ _ _ _ _
      have coord : N.i=(padicValRat 2 t.val).toNat := grid_index_val _ _ t.property
      have hi : (padicValRat 2 t.val).toNat < R.u := by
        change 0<height T.wires R.u*(R.u-_) at ha
        by_contra! h
        simp [Nat.sub_eq_zero_of_le h] at ha
      let rg := rowGroup T.graph N.groups
      let cg := columnGroup T.graph N.groups
      have bound := count lam hl reach hs hact rg cg D.packet (fun e => (D.slot e).val)
        N.weight t.val
      rw [←ra,←ru] at bound
      have cardBound := bound hi R.level R.size N.weightPositive ppos D.packing
      change ((N.points.length * (retained rg cg D.packet (fun e => (D.slot e).val) N.i
        (nodePrecision T.wires R.a R.u T.p t.val) N.weight).card * 64 : ℕ) : ℝ) ≤ _
      rw [points,coord]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cardBound (by positivity)) (by norm_num)
    · simp; positivity
  · have hcard : gridSet.card≤2^(R.a+1) :=
      card_image_le.trans ((card_le_card (erase_subset _ _)).trans_eq (card_range _))
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    calc (gridSet.card:ℝ)*((Q:ℝ)*B*64) ≤ (2^(R.a+1):ℕ)*((Q:ℝ)*B*64) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp [B]; positivity)
         _ = _ := by dsimp [Q,B]; push_cast; ring

end ModeCount.Creation
