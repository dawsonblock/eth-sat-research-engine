import ModeCount.Deformation
import ModeCount.TaperedRecovery

namespace ModeCount
open Finset Polynomial Hermite Deformation
open scoped Polynomial
variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]

def roots (a : ℕ) := (range (2^(a+1))).image (point (2^a))

private theorem roots_card (a : ℕ) : (roots a).card = 2*2^a := by
  have hinj : Function.Injective (point (2^a)) := by intro x y he; simpa [point] using he
  simp [roots, card_image_of_injective _ hinj, pow_succ, Nat.mul_comm]

private theorem roots_zero (a : ℕ) : 0 ∈ roots a := by
  apply mem_image.mpr
  refine ⟨2^a, mem_range.mpr ?_, by simp [point]⟩
  rw [pow_succ]
  have := Nat.two_pow_pos a
  omega

private theorem slot_difference (a : ℕ) (x y : Fin (2^a)) :
    (y.val:ℚ)-x.val ∈ roots a := by
  let L := 2^a
  have hx : x.val < L := x.isLt
  have hy : y.val < L := y.isLt
  apply mem_image.mpr
  refine ⟨L+y.val-x.val, mem_range.mpr ?_, ?_⟩
  · rw [pow_succ]
    dsimp [L] at *; omega
  · have h : x.val ≤ L+y.val := by omega
    unfold point
    push_cast [Nat.cast_sub h]
    dsimp [L]
    push_cast
    ring

/-- Actual polynomial in the Cauchy deformation. Bits at opposite ends are
independent until contraction at the origin. A and B can be arbitrary products
of lifted vertex entries with the indicated wire assignments. -/
noncomputable def deformation (a : ℕ) (packet : E → P) (slot : E → Fin (2^a))
    (A B : (E → Bool) → ℚ) : ℚ[X] :=
  ∑ xb, ∑ yb, C (A yb * B xb) * ∏ x, selector (yb x)
    (∑ y, wireKernel (roots a) packet (fun e => ((slot e).val:ℚ)) x y * C (bit (xb y)))

theorem deformation_origin (a : ℕ) (packet : E → P) (slot : E → Fin (2^a))
    (hs : Function.Injective (fun e => (packet e,slot e))) (A B : (E → Bool) → ℚ) :
    (deformation a packet slot A B).eval 0 = ∑ xb, A xb*B xb := by
  have hinj : Function.Injective (fun e => (packet e, ((slot e).val:ℚ))) := by
    intro e f h
    apply hs
    exact Prod.ext (Prod.mk.inj h).1 (Fin.ext (by exact_mod_cast (Prod.mk.inj h).2))
  have sel (b : Bool) (z : ℚ[X]) : (selector b z).eval 0 = selector b (z.eval 0) := by
    cases b <;> simp [selector]
  simp only [deformation, eval_finsetSum, eval_mul, eval_C, eval_prod, sel]
  exact at_origin _ (roots_zero a) _ _ hinj A B

theorem deformation_degree (a : ℕ) (packet : E → P) (slot : E → Fin (2^a))
    (A B : (E → Bool) → ℚ) :
    (deformation a packet slot A B).natDegree ≤ Fintype.card E*(2*2^a-1) := by
  classical
  have hk (x y : E) : (wireKernel (roots a) packet (fun e => ((slot e).val:ℚ)) x y).natDegree ≤ 2*2^a-1 := by
    unfold wireKernel
    split_ifs
    · apply (natDegree_C_mul_le ..).trans
      apply le_trans (natDegree_prod_le _ _)
      simp [card_erase_of_mem (slot_difference a (slot x) (slot y)), roots_card]
    · simp
  unfold deformation
  apply natDegree_sum_le_of_forall_le
  intro xb _
  apply natDegree_sum_le_of_forall_le
  intro yb _
  apply (natDegree_C_mul_le ..).trans
  apply le_trans (natDegree_prod_le _ _)
  calc _ ≤ ∑ _x : E, (2*2^a-1) := by
          apply sum_le_sum
          intro x _
          have hlocal : (∑ y, wireKernel (roots a) packet (fun e => ((slot e).val:ℚ)) x y *
              C (bit (xb y))).natDegree ≤ 2*2^a-1 := by
            apply natDegree_sum_le_of_forall_le
            intro y _
            rw [mul_comm]
            exact (natDegree_C_mul_le ..).trans (hk x y)
          cases h : yb x <;> simp only [selector, Bool.false_eq_true, ite_false, ite_true]
          · exact (natDegree_sub_le _ _).trans (max_le (by simp) hlocal)
          · exact hlocal
       _ = _ := by simp

/-- Recover the original contraction modulo 2^p from independently lifted
jets of its actual Cauchy deformation. No degree or reconstruction identity
is an input. The evaluator supplying those jets is a separate obligation. -/
theorem parent_from_jets (a u p : ℕ) (hu0 : 0<u) (hu : u≤a) (hM : u≤Fintype.card E)
    (packet : E → P) (slot : E → Fin (2^a))
    (hs : Function.Injective (fun e => (packet e,slot e))) (A B : (E → Bool) → ℚ)
    (jet : ℚ → ℕ → ℚ) :
    let M := Fintype.card E
    let h := (3*M+u-1)/u
    let S := grid (a+1) (2^a)
    let F := deformation a packet slot A B
    (∀ t ∈ S, ∀ j < taper u h t, ∃ e ∈ twoIntegral,
      jet t j-(F.comp (C ((2:ℚ)^(a+1))*X+C t)).coeff j =
        (2:ℚ)^(p+allowance a M h t)*e) →
    ∃ e ∈ twoIntegral, (∑ t ∈ S, ∑ j ∈ range (taper u h t), jet t j * gridWeight a u h t j) -
      (∑ xb, A xb*B xb) = (2:ℚ)^p*e := by
  dsimp only
  intro hj
  rw [← deformation_origin a packet slot hs A B]
  exact tapered_recovery a u _ p hu0 hu hM _ jet (deformation_degree _ _ _ _ _) hj

#print axioms parent_from_jets
end ModeCount
