import ModeCount.NormalizedKernel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

namespace ModeCount.Packet
open Finset Normalized

/-- Same-packet real columns classified by the child owner and residue. The
predicate is true on columns retained by the row's own group. -/
def tileOf {W : Type*} (slot : W → ℕ) (localColumn : W → Bool) (i : ℕ) (y : W) :
    Option (Fin (2^(i+1))) :=
  if localColumn y then none else some ⟨slot y % 2^(i+1),Nat.mod_lt _ (by positivity)⟩

/-- The full Cauchy row sum, with no prescribed column partition identity.
Each local column occurs once. Each crossing column occurs once at precisely
its residue tile and its integer geometric index. -/
theorem split_columns {R W : Type*} [CommRing R] [Fintype W]
    (slot : W → ℕ) (localColumn : W → Bool) (S : Finset ℤ)
    (K i : ℕ) (t x : ℤ) (z invOdd : R) (bit : W → R) :
    let bucket := tileOf slot localColumn i
    (∑ c, value S K t ((slot c:ℤ)-x) z invOdd * bit c) =
      (∑ c : {c // bucket c = none}, value S K t ((slot c.val:ℤ)-x) z invOdd * bit c.val) +
      ∑ l : Fin (2^(i+1)), ∑ c : {c // bucket c = some l},
        value S K t ((l.val:ℤ)-x+2^(i+1)*((slot c.val / 2^(i+1):ℕ):ℤ)) z invOdd * bit c.val := by
  classical
  dsimp only
  rw [← Fintype.sum_fiberwise (tileOf slot localColumn i)
    (fun c => value S K t ((slot c:ℤ)-x) z invOdd * bit c),Fintype.sum_option]
  congr 1
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  rintro ⟨c,hc⟩ _
  dsimp only
  have residue : slot c % 2^(i+1) = l.val := by
    cases h : localColumn c <;> simp [tileOf,h] at hc
    exact congrArg Fin.val hc
  have he : l.val + 2^(i+1)*(slot c / 2^(i+1)) = slot c := by
    rw [← residue,Nat.mod_add_div]
  have hz : (l.val:ℤ)+2^(i+1)*((slot c/2^(i+1):ℕ):ℤ) = slot c := by exact_mod_cast he
  rw [show (l.val:ℤ)-x+2^(i+1)*((slot c/2^(i+1):ℕ):ℤ) = slot c-x by linarith]

end ModeCount.Packet
