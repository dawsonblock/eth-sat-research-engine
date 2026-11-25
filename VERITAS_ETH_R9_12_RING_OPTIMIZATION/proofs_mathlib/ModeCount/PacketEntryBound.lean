import ModeCount.PacketChoiceCost
import ModeCount.PackingSchedule
import ModeCount.Subexponential

namespace ModeCount.Packet
open Real Finset
open scoped Classical

theorem scheduled_packet_width (lam d s : ℕ) (low : 2^(lam-1) ≤ s) :
    (2^aSched lam d)^1000 ≤ s := by
  have h := packet_exponent_bound lam d
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans low

/-- Number of row-choice candidates, including rejected histograms. Per-choice
ring arithmetic and evaluation of the affine row entries are separate costs. -/
theorem entry_choice_bound {Row Tag : Type*} [Fintype Row] [DecidableEq Row] [Fintype Tag] [DecidableEq Tag]
    {lam d s p : ℕ} (b : Powers Row Tag p) (hlam : 64≤lam)
    (low : 2^(lam-1) ≤ s) (high : s ≤ 2^lam)
    (rows : Fintype.card Row≤2^aSched lam d)
    (fits : ∑ z, (b z).val≤Fintype.card Row) :
    (Fintype.card (Row → Option (PositiveTags b)):ℝ) ≤ exp ((s:ℝ)/√lam) := by
  let L := 2^aSched lam d
  have small : L^1000 ≤ s := scheduled_packet_width _ _ _ low
  have Ls := (Nat.le_self_pow (n:=1000) (by decide) L).trans small
  have bits : s+1 < 2^((s+1).log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have count := packet_choice_count b L rows fits
  have count' : Fintype.card (Row → Option (PositiveTags b)) ≤ 2^(L*((s+1).log2+1)) := by
    rw [Nat.mul_comm L, pow_mul]
    exact count.trans (Nat.pow_le_pow_left (by omega) L)
  apply (show (Fintype.card (Row → Option (PositiveTags b)):ℝ) ≤
    (2:ℝ)^(L*((s+1).log2+1)) by exact_mod_cast count').trans
  exact natPow_le_exp (by omega) low (entry_exponent_le small high hlam ((Nat.two_pow_pos _).trans_le low))

end ModeCount.Packet
