import ModeCount.SparseBranchProgram

namespace ModeCount.SparseScanCost
open Finset SparseGroupedCount SparseBranchProgram SparseArrayScan

theorem volume_bound {r : ℕ} (d : Fin r → ℕ) (limit : ℕ) (small : ∀ j,d j≤limit) :
    volume d ≤ (limit+1)^r := by
  induction r with
  | zero => simp [volume]
  | succ r ih =>
    rw [volume,pow_succ']
    exact Nat.mul_le_mul (Nat.succ_le_succ (small 0)) (ih (Fin.tail d) (fun j => small j.succ))

variable {I V G H : Type} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
  [Fintype G] [LinearOrder G] [Fintype H] [LinearOrder H]

private theorem block_size (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H) (b : G×H) :
    size ms rg cg b ≤ Fintype.card I*Fintype.card V := by
  let inject := fun x : Block ms rg cg b => (x.val.1,x.val.2.val)
  have unique : Function.Injective inject := by
    rintro ⟨⟨i,v⟩,hx⟩ ⟨⟨j,w⟩,hy⟩ eq
    obtain rfl : i=j := congrArg Prod.fst eq
    obtain rfl : v=w := Subtype.ext (congrArg Prod.snd eq)
    rfl
  simpa [size] using Fintype.card_le_of_injective inject unique

/-- The source ticks r+1 for every array it visits, including arrays that
fail the degree test. This prices the scan's policy charge in isolation. -/
theorem scan_charge {r : ℕ} (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H)
    (flat : Fin r ≃ G×H) :
    let d := size ms rg cg ∘ flat
    scanSum d (fun _ => r+1) = volume d*(r+1) ∧
    volume d*(r+1) ≤ (Fintype.card I*Fintype.card V+1)^r*(r+1) := by
  dsimp only
  constructor
  · simp [scanSum,List.sum_ofFn]
  · apply Nat.mul_le_mul_right
    exact volume_bound _ _ (fun j => block_size ms rg cg (flat j))

end ModeCount.SparseScanCost
