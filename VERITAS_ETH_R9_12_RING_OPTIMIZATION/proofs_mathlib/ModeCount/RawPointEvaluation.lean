import ModeCount.RawDeformation
import ModeCount.RawLayout

namespace ModeCount.Creation
open Finset Polynomial Hermite Normalized Deformation RawLayout
open scoped Polynomial Classical

variable {E G P A : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
    [Fintype P] [DecidableEq P] [CommRing A] {F : twoIntegral[X]} {ell : ℕ}

private theorem eval_normalized (q : twoIntegral[X] →+* A) (K c n d : ℕ) :
    q (integralKernel K c n d) =
      value ((range (2^K)).image (signedNode c)) K (signedNode c n) (signedNode c d)
        (q X) (q (C (oddInverse K c))) := by
  have hf (m : ℤ) : q (Normalized.factor K (signedNode c n) m X) = Normalized.factor K (signedNode c n) m (q X) := by
    by_cases he : m = signedNode c n <;> simp [Normalized.factor,he,map_ofNat]
  by_cases he : signedNode c d = signedNode c n <;> simp [integralKernel,value,he,hf,map_prod,map_ofNat]

private theorem packet_row (q : twoIntegral[X] →+* A) (a n : ℕ) (pkt : E → P)
    (sl : E → Fin (2^a)) (r : E) (x : E → Bool) :
    q (∑ c, rawKernel a n pkt sl r c * C (bit (x c))) =
    ∑ c : Column pkt (pkt r),
      value ((range (2^(a+1))).image (signedNode (2^a))) (a+1) (signedNode (2^a) n)
        ((sl c.val).val-(sl r).val : ℤ) (q X) (q (C (oddInverse (a+1) (2^a)))) * bit (x c.val) := by
  classical
  have off (c : E) : signedNode (2^a) (slotIndex a (sl r) (sl c)) =
      ((sl c).val:ℤ)-(sl r).val := by
    have hr := (sl r).isLt
    simp [signedNode,slotIndex,Nat.cast_sub (show (sl r).val ≤ 2^a+(sl c).val by omega)]
    ring
  rw [map_sum, ← Fintype.sum_fiberwise pkt]
  rw [sum_eq_single (pkt r)]
  · apply sum_congr rfl
    intro c _
    have hbit : q (C (bit (x c.val))) = bit (x c.val) := by cases x c.val <;> simp [bit]
    simp [rawKernel,c.property,eval_normalized,off,hbit]
  · intro k _ h
    apply sum_eq_zero
    intro c _
    simp [rawKernel,c.property,Ne.symm h]
  · simp

/-- Reading the raw frozen polynomial at an arbitrary working-ring point
gives the packet evaluator's unexpanded dense point. Group and packet
membership come from edge identities and endpoint maps. -/
theorem raw_eval_point (red : RingUV F ell →+* A) (z : A) (a n : ℕ)
    (rg cg : E → G) (pkt : E → P) (sl : E → Fin (2^a))
    (old : ∀ g, Packet.Bits (label rg cg) g → RingUV F ell) :
    let weights := fun y x => ∏ g, old g (groupBits (label rg cg) (Sum.elim y x) g)
    let q := (eval₂RingHom red z).comp (mapRingHom (scalarUV F ell))
    (eval₂RingHom red z) (rawPolynomial (F := F) (ell := ell) a n pkt sl weights) =
      rawPoint rg cg pkt (fun e => (sl e).val) (fun g y => red (old g y))
        ((range (2^(a+1))).image (signedNode (2^a))) (a+1) (signedNode (2^a) n)
        (q X) (q (C (oddInverse (a+1) (2^a)))) := by
  classical
  dsimp only
  let ev := eval₂RingHom red z
  let q := ev.comp (mapRingHom (scalarUV F ell))
  let eqv := Equiv.sumArrowEquivProdArrow E E Bool
  unfold rawPoint rawPolynomial
  rw [← Fintype.sum_prod_type',map_sum]
  symm
  apply Fintype.sum_equiv eqv
  intro bits
  have reconstruct : Sum.elim (eqv bits).1 (eqv bits).2 = bits := by
    funext e; cases e <;> rfl
  have evC (w : RingUV F ell) : eval₂RingHom red z (C w) = red w := eval₂_C ..
  simp only [map_mul,evC,map_prod,reconstruct]
  change _ = q (rowProduct (rawKernel a n pkt sl) (fun c => bits (.inr c)) (fun r => bits (.inl r))) *
    (∏ g, red (old g (groupBits (label rg cg) bits g)))
  rw [mul_comm (q _)]
  congr 1
  unfold rowProduct
  rw [map_prod]
  apply prod_congr rfl
  intro r _
  cases hb : bits (.inl r) <;> simp only [selector,hb,Bool.false_eq_true,ite_false,ite_true,map_sub,map_one,
    packet_row q a n pkt sl r (fun c => bits (.inr c))]
  all_goals rfl

end ModeCount.Creation
