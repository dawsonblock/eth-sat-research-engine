import ModeCount.RootEntryExpressions
import ModeCount.PacketAddress

namespace ModeCount.RootEntry
open Finset

/-- Reading the table address of a Boolean word returns its original index,
including the only address of a zero-arity tensor. -/
theorem address_word (n w : ℕ) (small : w<2^n) :
    address (fun j : Fin n => w.testBit j.val) = w := by
  induction n generalizing w with
  | zero =>
    have : w=0 := by simpa using small
    simp [address,this]
  | succ n ih =>
    have h := ih (w/2) ((Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using small))
    have low : (w.testBit 0).toNat = w%2 := by
      rw [Nat.testBit_zero]; by_cases b : w%2=1 <;> simp [b] <;> omega
    simp only [address,Nat.shiftLeft_eq,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.testBit_succ,
      low,pow_zero,mul_one,pow_succ,←Nat.mul_assoc,←Finset.sum_mul] at *
    omega

theorem address_assignment (n : ℕ) (bits : Fin n → Bool) :
    address bits = ((PacketAddress.bits n).symm bits).val := by
  obtain ⟨w,rfl⟩ := (PacketAddress.bits n).surjective bits
  rw [Equiv.symm_apply_apply]
  exact address_word n w w.isLt

theorem equality_spec (bits : List Bool) :
    equality bits = true ↔ ∀ x∈bits, ∀ y∈bits, x=y := by
  cases bits with
  | nil => simp [equality]
  | cons a as =>
    change (a::as).all (fun x => x==a) = true ↔ _
    rw [List.all_eq_true]
    constructor
    · intro all x hx y hy
      exact (beq_iff_eq.mp (all x hx)).trans (beq_iff_eq.mp (all y hy)).symm
    · intro all x hx
      exact beq_iff_eq.mpr (all x hx a List.mem_cons_self)

theorem clause_spec {n : ℕ} (bits signs : Fin n → Bool) :
    clause (List.ofFn bits) (List.ofFn signs) = true ↔ ∃ j, bits j = signs j := by
  induction n with
  | zero => simp [clause]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    change ((bits 0 == signs 0) || clause (List.ofFn _) (List.ofFn _)) = true ↔ _
    rw [Bool.or_eq_true,beq_iff_eq,ih]
    exact (Fin.exists_fin_succ (P := fun j => bits j = signs j)).symm

end ModeCount.RootEntry
