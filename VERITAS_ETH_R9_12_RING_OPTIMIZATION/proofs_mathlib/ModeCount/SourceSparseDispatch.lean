import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

namespace ModeCount.SourceCNF

inductive CountBranch | bounded | clause | parity
deriving DecidableEq

def selectBranch (n m : ℕ) : CountBranch :=
  if n < 20 then .bounded
  else
    let lam := (n - 1).size
    let nu := (lam - 1).size
    if m ≤ n * nu then .clause else .parity

private theorem size_pred_clog (n : ℕ) : (n - 1).size = Nat.clog 2 n := by
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    have pow := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_refl (Nat.clog 2 n))
    have pos := Nat.two_pow_pos (Nat.clog 2 n)
    omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have b := Nat.lt_size_self (n - 1)
    omega

theorem selector_exact (n m : ℕ) :
    selectBranch n m =
      if n < 20 then .bounded
      else if m ≤ n * Nat.clog 2 (Nat.clog 2 n) then .clause else .parity := by
  simp [selectBranch, size_pred_clog]

end ModeCount.SourceCNF
