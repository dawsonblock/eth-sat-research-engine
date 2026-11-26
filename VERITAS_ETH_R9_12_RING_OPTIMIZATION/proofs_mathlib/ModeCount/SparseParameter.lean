import Mathlib.Tactic
import Mathlib.Data.Nat.Size

namespace ModeCount.SparseParameter
open Finset

def gamma (k : ℕ) := 4 * ∑ j ∈ range (k-1), 3^j
def cost (k M : ℕ) := 4 * ∑ j ∈ range (k-1), (3*M)^j
def bits (k M : ℕ) := (4*cost k M*M-1).size

def acceptable (k num den t : ℕ) :=
  gamma k ≤ 2^t ∧ gamma k * bits k (2^t) * den ≤ 2^t * num

instance (k num den t : ℕ) : Decidable (acceptable k num den t) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem gamma_pos {k : ℕ} (hk : 2≤k) : 4≤gamma k := by
  have one := single_le_sum (f:=fun j : ℕ => 3^j) (fun _ _ => Nat.zero_le _)
    (show 0∈range (k-1) by simp; omega)
  simp only [pow_zero] at one
  unfold gamma
  omega

/-- At a dyadic trial M=2^t the bit length in the stopping test is at
most linear in t. This estimate includes the ceiling at exact powers of two. -/
theorem bits_bound (k t : ℕ) : bits k (2^t) ≤ 4+k+(t+2)*k+t := by
  let v := 2^((t+2)*k)
  have term (j : ℕ) (hj : j∈range (k-1)) : (3*2^t)^j ≤ v := by
    have base : 3*2^t ≤ 2^(t+2) := by rw [pow_add]; omega
    exact (Nat.pow_le_pow_left base j).trans (by
      rw [←pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.mul_le_mul_left _ (by have := mem_range.mp hj; omega))
  have sum := sum_le_sum term
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  have kpow : k-1 ≤ 2^k := by have := @Nat.lt_two_pow_self k; omega
  have bound := sum.trans (Nat.mul_le_mul_right v kpow)
  have product : 4*cost k (2^t)*2^t ≤ 2^(4+k+(t+2)*k+t) := by
    unfold cost
    simp only [pow_add]
    change 4*(4*_)*2^t ≤ (16*2^k)*v*2^t
    have h := Nat.mul_le_mul_right (2^t) (Nat.mul_le_mul_left 16 bound)
    convert h using 1 <;> ring
  exact Nat.size_le.mpr (by
    have := Nat.two_pow_pos (4+k+(t+2)*k+t)
    omega)

def scale (k den : ℕ) := gamma k*den*(4+3*k+1)+gamma k+1

private theorem size_power {x : ℕ} (hx : 0<x) : 2^x.size ≤ 2*x := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (Nat.size_pos.mpr hx))
  have low : 2^j ≤ x := Nat.lt_size.mp (by omega)
  rw [eq,pow_succ]
  omega

/-- A passing dyadic trial bounded by a linear factor times its bit length. -/
theorem bounded_trial (k num den : ℕ) (hn : 0<num) : ∃ t,acceptable k num den t ∧
    2^t ≤ 16*scale k den*((scale k den).size+1) := by
  let F := scale k den
  let z := F.size
  let r := (4*z+4).size
  let t := z+r
  have zpos : F < 2^z := Nat.lt_size_self _
  have rpos : 4*z+4 < 2^r := Nat.lt_size_self _
  have small : r ≤ z+3 := by
    apply Nat.size_le.mpr
    have := @Nat.lt_two_pow_self z
    rw [pow_add]; omega
  have growth : F*(t+1) ≤ 2^t := by
    rw [show 2^t=2^z*2^r from pow_add ..]
    exact Nat.mul_le_mul zpos.le (by dsimp [t]; omega)
  have work := Nat.mul_le_mul_right den (Nat.mul_le_mul_left (gamma k) (bits_bound k t))
  have factor : gamma k * den * (4+3*k+1) ≤ F := by dsimp [F,scale]; omega
  have g : gamma k ≤ F := by dsimp [F,scale]; omega
  have price : gamma k*(4+k+(t+2)*k+t)*den ≤ F*(t+1) := by
    calc
      _ = (gamma k*den)*(4+k+(t+2)*k+t) := by ring
      _ ≤ (gamma k*den)*((4+3*k+1)*(t+1)) := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.zero_le (k*t)]
      _ = (gamma k*den*(4+3*k+1))*(t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ factor
  have large : F ≤ 2^t := (Nat.le_mul_of_pos_right F (Nat.succ_pos t)).trans growth
  refine ⟨t,⟨g.trans large,((work.trans price).trans growth).trans (Nat.le_mul_of_pos_right _ hn)⟩,?_⟩
  have up := Nat.mul_le_mul (size_power (x:=F) (by dsimp [F,scale]; omega))
    (size_power (x:=4*z+4) (by omega))
  rw [show 2^t=2^z*2^r from pow_add ..]
  apply up.trans_eq
  change (2*F)*(2*(4*z+4))=16*F*(z+1)
  ring

theorem exists_trial (k num den : ℕ) (hn : 0<num) : ∃ t,acceptable k num den t :=
  (bounded_trial k num den hn).imp fun _ h => h.1

/-- First exponent meeting both conditions in the source doubling loops. -/
noncomputable def exponent (k num den : ℕ) (hn : 0<num) :=
  Nat.find (exists_trial k num den hn)

theorem first_trial (k num den : ℕ) (hk : 2≤k) (hn : 0<num) :
    let t := exponent k num den hn
    2 ≤ 2^t ∧ acceptable k num den t ∧ ∀ j<t, ¬acceptable k num den j := by
  let h := exists_trial k num den hn
  have hit := Nat.find_spec h
  exact ⟨(by decide : 2≤4).trans ((gamma_pos hk).trans hit.1),hit,fun _ hj => Nat.find_min h hj⟩

theorem selected_bound (k num den : ℕ) (hn : 0<num) :
    2^exponent k num den hn ≤ 16*scale k den*((scale k den).size+1) := by
  obtain ⟨t,pass,cap⟩ := bounded_trial k num den hn
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.find_min' _ pass)).trans cap

end ModeCount.SparseParameter
