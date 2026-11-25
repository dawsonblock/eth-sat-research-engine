import ModeCount.ConstructedChild
import ModeCount.JetCoordinates
import ModeCount.GridNormalization

namespace ModeCount.Creation
open Finset Polynomial Hermite Deformation Normalized
open scoped Polynomial

def signedNode (c n : ℕ) : ℤ := (n : ℤ) - c
private def derivative (K c : ℕ) : ℤ :=
  ∏ m ∈ (range (2^K)).erase c, ((c : ℤ)-m)

private theorem derivative_ne (K c : ℕ) : derivative K c ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro m hm
  have := (mem_erase.mp hm).1
  omega

noncomputable def oddInverse (K c : ℕ) : twoIntegral :=
  let o := oddPart (derivative K c)
  ⟨(o : ℚ)⁻¹, by
    have h := odd_oddPart (derivative_ne K c)
    have hv : padicValInt 2 o = 0 := padicValInt.eq_zero_iff.mpr
      (Or.inr (Or.inr (by obtain ⟨k,hk⟩ := h; intro ⟨j,hj⟩; omega)))
    change 0 ≤ padicValRat 2 ((o : ℚ)⁻¹)
    simp [padicValRat.inv, padicValRat.of_int, hv]⟩

/-- Normalized polynomial at a signed grid node, before modular reduction. -/
noncomputable def integralKernel (K c n d : ℕ) : twoIntegral[X] :=
  Normalized.value ((range (2^K)).image (signedNode c)) K
    (signedNode c n) (signedNode c d) X (C (oddInverse K c))

/-- Clearing the derivative in the integral lift identifies the actual normalized
kernel with the shifted rational Cauchy polynomial. -/
theorem integralKernel_map (K c n d : ℕ) (hc : c < 2^K) (hn : n < 2^K) (hd : d < 2^K) :
    (integralKernel K c n d).map twoIntegral.subtype =
    (cauchy ((range (2^K)).image (point c)) (point c d)).comp
      (C ((2:ℚ)^K)*X + C (point c n)) := by
  classical
  let S := range (2^K)
  have inj : Function.Injective (point c) := by intro x y he; simpa [point] using he
  have h0 : point c c = 0 := by simp [point]
  have hden : (∏ v ∈ (S.image (point c)).erase 0, -v) = (derivative K c : ℚ) := by
    rw [← h0, ← image_erase inj, prod_image (fun _ _ _ _ he => inj he)]
    simp [S, derivative, point, Int.cast_prod, neg_sub]
  have ho := odd_oddPart (derivative_ne K c)
  have hnz : oddPart (derivative K c) ≠ 0 := by intro h; simp [h] at ho
  have hinv : (oddPart (derivative K c) : twoIntegral[X]) * C (oddInverse K c) = 1 := by
    rw [show (oddPart (derivative K c) : twoIntegral[X]) =
      C (oddPart (derivative K c) : twoIntegral) by simp]
    rw [← C_mul, ← C_1]
    congr 1
    apply Subtype.ext
    simpa [oddInverse] using mul_inv_cancel₀ (show ((oddPart (derivative K c):ℤ):ℚ) ≠ 0 by exact_mod_cast hnz)
  have h := lifted_grid_product K n c d hn hc hd (X : twoIntegral[X]) (C (oddInverse K c)) hinv
  change (derivative K c : twoIntegral[X]) * integralKernel K c n d = _ at h
  have h' := congrArg (Polynomial.map twoIntegral.subtype) h
  simp only [Polynomial.map_mul,Polynomial.map_intCast, Polynomial.map_prod, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_X] at h'
  have hdc : C (derivative K c : ℚ) ≠ 0 := by
    simpa using (show (derivative K c : ℚ) ≠ 0 by exact_mod_cast derivative_ne K c)
  apply mul_left_cancel₀ hdc
  rw [show C (derivative K c : ℚ) = (derivative K c : ℚ[X]) by simp, h']
  rw [cauchy, mul_comp, C_comp, hden, Polynomial.prod_comp, ← image_erase inj,
    prod_image (fun _ _ _ _ he => inj he)]
  rw [← mul_assoc, show (derivative K c : ℚ[X]) * C (derivative K c : ℚ)⁻¹ = 1 by
    rw [show (derivative K c : ℚ[X]) = C (derivative K c : ℚ) by simp, ← C_mul, mul_inv_cancel₀ (by exact_mod_cast derivative_ne K c), C_1], one_mul]
  apply prod_congr rfl
  intro m hm
  simp [sub_comp, point, Polynomial.C_ofNat]
  ring


variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]

def slotIndex (a : ℕ) (r c : Fin (2^a)) := 2^a+c.val-r.val

theorem slot_spec (a : ℕ) (r c : Fin (2^a)) :
    slotIndex a r c < 2^(a+1) ∧ point (2^a) (slotIndex a r c) = (c.val:ℚ)-r.val := by
  have hr := r.isLt
  have hc := c.isLt
  have le : r.val ≤ 2^a+c.val := by omega
  constructor
  · simp only [slotIndex,pow_succ]; omega
  · simp [point,slotIndex,Nat.cast_sub le]; ring

noncomputable def rowProduct {A : Type*} [CommRing A]
    (kernel : E → E → A[X]) (x y : E → Bool) : A[X] :=
  ∏ r, selector (y r) (∑ c, kernel r c * C (bit (x c)))

noncomputable def rawKernel (a n : ℕ) (packet : E → P) (slot : E → Fin (2^a))
    (r c : E) : twoIntegral[X] :=
  if packet r = packet c then integralKernel (a+1) (2^a) n (slotIndex a (slot r) (slot c))
  else 0

omit [Fintype E] [DecidableEq E] in
private theorem rawKernel_map (a n : ℕ) (hn : n < 2^(a+1)) (packet : E → P)
    (slot : E → Fin (2^a)) (r c : E) :
    ((rawKernel a n packet slot r c).map twoIntegral.subtype) =
    (wireKernel (roots a) packet (fun e => ((slot e).val:ℚ)) r c).comp
      (C ((2:ℚ)^(a+1))*X+C (point (2^a) n)) := by
  by_cases hp : packet r = packet c
  · have hc : 2^a < 2^(a+1) := by rw [pow_succ]; have := Nat.two_pow_pos a; omega
    simpa [rawKernel,wireKernel,hp,roots,(slot_spec a (slot r) (slot c)).2] using
      integralKernel_map (a+1) (2^a) n (slotIndex a (slot r) (slot c)) hc hn (slot_spec ..).1
  · simp [rawKernel,wireKernel,hp]

omit [DecidableEq E] in
private theorem rowProduct_map (a n : ℕ) (hn : n < 2^(a+1))
    (packet : E → P) (slot : E → Fin (2^a)) (x y : E → Bool) :
    (rowProduct (rawKernel a n packet slot) x y).map twoIntegral.subtype =
    (rowProduct (wireKernel (roots a) packet (fun e => ((slot e).val:ℚ))) x y).comp
      (C ((2:ℚ)^(a+1))*X+C (point (2^a) n)) := by
  classical
  unfold rowProduct
  rw [Polynomial.map_prod, Polynomial.prod_comp]
  apply prod_congr rfl
  intro r _
  cases h : y r <;>
    simp [selector,Polynomial.map_sum, Polynomial.sum_comp,sub_comp,
      rawKernel_map a n hn,bit, apply_ite] <;> apply sum_congr rfl <;> intro c _ <;> cases hbit : x c <;> simp


noncomputable def scalarUV {A : Type*} [CommRing A] (F : A[X]) (ell : ℕ) :
    A →+* RingUV F ell :=
  (algebraMap (AdjoinRoot F) (RingUV F ell)).comp (algebraMap A (AdjoinRoot F))

private theorem coordinate_scalar {A : Type*} [CommRing A] {F : A[X]} (h : F.Monic)
    (ell v b : ℕ) (s : A) (w : RingUV F ell) :
    coordinate h (scalarUV F ell s * w) v b = s * coordinate h w v b := by
  unfold scalarUV coordinate
  simp only [RingHom.comp_apply, ← Algebra.smul_def, map_smul, coeff_smul]
  simp only [smul_eq_mul]
  rw [← Algebra.smul_def, map_smul, coeff_smul, smul_eq_mul]

private theorem coordinate_sum {A I : Type*} [CommRing A] {F : A[X]} (h : F.Monic)
    {ell : ℕ} (v b : ℕ) (s : Finset I) (f : I → RingUV F ell) :
    coordinate h (∑ i ∈ s, f i) v b = ∑ i ∈ s, coordinate h (f i) v b := by
  simp [coordinate, map_sum, finsetSum_coeff]

/-- Direct normalized deformation of the raw graph. The joint weight is the
product of its frozen row and column tensors in the two-variable algebra. -/
noncomputable def rawPolynomial {F : twoIntegral[X]} {ell : ℕ} (a n : ℕ)
    (packet : E → P) (slot : E → Fin (2^a))
    (weight : (E → Bool) → (E → Bool) → RingUV F ell) : (RingUV F ell)[X] :=
  ∑ y, ∑ x, (rowProduct (rawKernel a n packet slot) x y).map (scalarUV F ell) * C (weight y x)

private theorem joint_eq (a : ℕ) (packet : E → P) (slot : E → Fin (2^a))
    (weight : (E → Bool) → (E → Bool) → ℚ) :
    jointDeformation a packet slot weight = ∑ y, ∑ x, C (weight y x) *
      rowProduct (wireKernel (roots a) packet (fun e => ((slot e).val:ℚ))) x y := by
  classical
  unfold jointDeformation deformation rowProduct
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp [ite_mul, apply_ite,ite_mul]

private theorem integral_sum {I : Type*} (S : Finset I) (f : I → twoIntegral) :
    (∑ i ∈ S, f i).val = ∑ i ∈ S, (f i).val := map_sum twoIntegral.subtype f S

/-- Every coefficient at every grid node is the corresponding Hasse
coefficient of the same frozen input, for every U,V coordinate. -/
theorem raw_lift_equality {F : twoIntegral[X]} (monic : F.Monic) {ell : ℕ}
    (a n : ℕ) (hn : n < 2^(a+1)) (packet : E → P) (slot : E → Fin (2^a))
    (weight : (E → Bool) → (E → Bool) → RingUV F ell) (v b j : ℕ) :
    (coordinate (ell := ell) monic ((rawPolynomial (F := F) (ell := ell) a n packet slot weight).coeff j) v b).val =
      ((jointDeformation a packet slot (fun y x => (coordinate (ell := ell) monic (weight y x) v b).val)).comp
        (C ((2:ℚ)^(a+1))*X+C (point (2^a) n))).coeff j := by
  classical
  simp only [rawPolynomial, joint_eq, Polynomial.sum_comp, finsetSum_coeff, mul_comp, C_comp,
    coeff_C_mul, coeff_mul_C, coeff_map, coordinate_sum, coordinate_scalar, integral_sum,
    Subring.coe_mul]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have h := congrArg (fun f : ℚ[X] => f.coeff j) (rowProduct_map a n hn packet slot x y)
  rw [coeff_map] at h
  rw [mul_comm]
  exact congrArg (fun z : ℚ => (coordinate (ell := ell) monic (weight y x) v b).val*z) h


def nodeIndex (a : ℕ) (t : ℚ) : ℕ := (⌊t⌋ + (2:ℤ)^a).toNat

private theorem index_point (a n : ℕ) : nodeIndex a (point (2^a) n) = n := by
  simp only [nodeIndex,point,Int.floor_intCast,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel,Int.toNat_natCast]

/-- Parent recovery for the raw normalized polynomial, with no jet
correspondence premise. Entries may couple arbitrary ports and coordinates. -/
theorem raw_parent_recovery {F : twoIntegral[X]} (monic : F.Monic) {ell : ℕ}
    (a u p : ℕ) (hu0 : 0<u) (hu : u≤a) (hM : u≤Fintype.card E)
    (packet : E → P) (slot : E → Fin (2^a)) (hs : Function.Injective (fun e => (packet e,slot e)))
    (weight : (E → Bool) → (E → Bool) → RingUV F ell) (v b : ℕ) :
    let M := Fintype.card E
    let h := (3*M+u-1)/u
    let prec := fun t => p+allowance a M h t
    let jet := fun t j => ((liftScalar (prec t)
      (coordinate (ell := ell) (monic.map (reduceScalar (prec t)))
        (((rawPolynomial (F := F) (ell := ell) a (nodeIndex a t) packet slot weight).map
          (reduceUV (reduceScalar (prec t)) F ell)).coeff j) v b) : twoIntegral) : ℚ)
    ∃ e ∈ twoIntegral, (∑ t ∈ grid (a+1) (2^a), ∑ j ∈ range (taper u h t),
      jet t j * gridWeight a u h t j) - (∑ x, (coordinate (ell := ell) monic (weight x x) v b).val) =
      (2:ℚ)^p*e := by
  apply parent_from_reduced_polynomials a u p hu0 hu hM packet slot hs
    (fun y x => (coordinate (ell := ell) monic (weight y x) v b).val) monic ell v b
    (fun t => rawPolynomial (F := F) (ell := ell) a (nodeIndex a t) packet slot weight)
  intro t ht j _
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
  rw [index_point]
  exact raw_lift_equality monic a n (mem_range.mp (mem_of_mem_erase hn)) packet slot weight v b j



variable {V Q : Type*} [Fintype V] [Fintype Q]
variable {F : twoIntegral[X]} {ell : ℕ}

/-- Both endpoint assignments address distinct edge occurrences, also on
parallel wires and on networks produced by the child constructor. -/
noncomputable def tensorWeight (H : Packet.ChildNetwork E V Q (RingUV F ell)) (y x : E → Bool) :=
  (∏ v, H.oldEntry v (Packet.partitionBits H.vertex v y)) *
    ∏ q, H.packetEntry q (Packet.partitionBits H.packet q x)

/-- Raw normalized jets recover the actual contraction of the input graph. -/
theorem network_parent_recovery (monic : F.Monic) (H : Packet.ChildNetwork E V Q (RingUV F ell))
    (a u p : ℕ) (hu0 : 0<u) (hu : u≤a) (hM : u≤Fintype.card E)
    (packet : E → P) (slot : E → Fin (2^a)) (hs : Function.Injective (fun e => (packet e,slot e)))
    (v b : ℕ) :
    let M := Fintype.card E
    let h := (3*M+u-1)/u
    let prec := fun t => p+allowance a M h t
    let jet := fun t j => ((liftScalar (prec t)
      (coordinate (ell := ell) (monic.map (reduceScalar (prec t)))
        (((rawPolynomial (F := F) (ell := ell) a (nodeIndex a t) packet slot (tensorWeight H)).map
          (reduceUV (reduceScalar (prec t)) F ell)).coeff j) v b) : twoIntegral) : ℚ)
    ∃ e ∈ twoIntegral, (∑ t ∈ grid (a+1) (2^a), ∑ j ∈ range (taper u h t),
      jet t j * gridWeight a u h t j) - (coordinate (ell := ell) monic H.contract v b).val =
      (2:ℚ)^p*e := by
  have h := raw_parent_recovery monic a u p hu0 hu hM packet slot hs (tensorWeight H) v b
  simpa only [Packet.ChildNetwork.contract, coordinate_sum, integral_sum, tensorWeight] using h



/-- Concrete Newton capacity for the frozen polynomial, before reduction. -/
theorem raw_degree (a n : ℕ) (pkt : E → P) (sl : E → Fin (2^a))
    (weight : (E → Bool) → (E → Bool) → RingUV F ell) :
    (rawPolynomial (F := F) (ell := ell) a n pkt sl weight).natDegree ≤ Fintype.card E*(2^(a+1)-1) := by
  classical
  let S := (range (2^(a+1))).image (signedNode (2^a))
  have inj : Function.Injective (signedNode (2^a)) := by intro x y he; simpa [signedNode] using he
  have card : S.card = 2^(a+1) := by simp [S,card_image_of_injective _ inj]
  have kernel (r c : E) : (rawKernel a n pkt sl r c).natDegree ≤ S.card-1 := by
    by_cases h : pkt r = pkt c
    · simp only [rawKernel,h,ite_true,integralKernel]
      apply Packet.kernel_degree
      exact mem_image.mpr ⟨_,mem_range.mpr (slot_spec a (sl r) (sl c)).1,rfl⟩
    · simp [rawKernel,h]
  unfold rawPolynomial
  apply natDegree_sum_le_of_forall_le
  intro y _
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply (natDegree_mul_C_le ..).trans (natDegree_map_le.trans ?_)
  unfold rowProduct
  apply (natDegree_prod_le ..).trans
  rw [← card,show Fintype.card E*(S.card-1) = ∑ _r : E, (S.card-1) by simp]
  apply sum_le_sum
  intro r _
  have h : (∑ c, rawKernel a n pkt sl r c * C (bit (x c))).natDegree ≤ S.card-1 := by
    apply natDegree_sum_le_of_forall_le
    intro c _
    exact (natDegree_mul_C_le ..).trans (kernel r c)
  cases y r
  · exact (natDegree_sub_le ..).trans (max_le (by simp) h)
  · exact h

end ModeCount.Creation
