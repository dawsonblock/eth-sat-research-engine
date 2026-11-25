import ModeCount.ReachableSchedule

namespace ModeCount.Creation
open Hermite Polynomial Packet RawLayout
open scoped Classical Polynomial

/-- Also holds at an empty child, where division by its wire count would
lose the depth information. Only a real active transition increases depth. -/
theorem reachable_depth {F : twoIntegral[X]} {ell C s lam : ℕ} {T : Input F ell}
    (reach : Reachable C s lam T) : T.depth+T.wires ≤ C*s := by
  induction reach with
  | root T hd hm _ _ => simpa [hd] using hm
  | @child T before D ha hu t ht hp g H ih =>
    have shrink := D.child_wire_bound t ht hp g
    have positive := D.positive.trans_le D.sizeBound
    dsimp only at shrink
    change T.depth+1+Fintype.card {e // label (rowGroup T.graph (D.layout t ht hp).groups)
      (columnGroup T.graph (D.layout t ht hp).groups) e=g} ≤ _
    omega

/-- Coefficient precision on the entire live path is polynomial in the input
scale, even for the last leaf. This bounds the residue payload per coordinate. -/
theorem reachable_precision_space {F : twoIntegral[X]} {ell C s lam : ℕ} {T : Input F ell}
    (reach : Reachable C s lam T) (lo : 2^(lam-1) ≤ s) :
    T.p ≤ C*s*(1+C*s*(40+16*s))*(2*s) := by
  have prev : aPrev lam T.depth ≤ lam :=
    (show aPrev lam T.depth≤aSched lam T.depth by unfold aSched; omega).trans (aSched_le _ _)
  have powBound : 2^lam≤2*s := by
    cases lam with
    | zero => simp at lo ⊢; omega
    | succ n => simp only [Nat.succ_sub_one,pow_succ] at *; omega
  have lamBound := (Nat.lt_two_pow_self (n:=lam)).le.trans powBound
  have depth := reachable_depth reach
  obtain ⟨_,_,prec⟩ := reachable_bounds reach
  apply prec.trans
  apply Nat.mul_le_mul _ ((Nat.pow_le_pow_right (by decide : 0<2) prev).trans powBound)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (by omega) (by omega)

end ModeCount.Creation
