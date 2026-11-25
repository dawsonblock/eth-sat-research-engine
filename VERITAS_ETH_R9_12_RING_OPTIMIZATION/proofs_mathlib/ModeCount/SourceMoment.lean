import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

namespace ModeCount.SourceMoment

/-- Column occurrences are paired with their current Boolean assignment in
the packet's port order. A column contributes only to its own residue tile. -/
def moment (xs : List (ℕ × Bool)) (tile width exponent : ℕ) : ℕ :=
  (xs.map (fun c => if c.1%width=tile then (c.1/width)^exponent * c.2.toNat else 0)).sum

/-- Evaluation with Python's three-argument natural pow semantics and mask. -/
def loop (tile width exponent p : ℕ) : List (ℕ × Bool) → ℕ → ℕ
  | [],v => v
  | (slot,bit)::xs,v =>
    let next := if slot%width=tile then
      (v + (((slot-tile)/width)^exponent % (2^p))*bit.toNat) &&& (2^p-1)
      else v
    loop tile width exponent p xs next

theorem loop_correct (tile width exponent p : ℕ) (xs : List (ℕ × Bool)) (v : ℕ) (hv : v<2^p) :
    loop tile width exponent p xs v = (v+moment xs tile width exponent) % 2^p := by
  induction xs generalizing v with
  | nil => simp [loop,moment,Nat.mod_eq_of_lt hv]
  | cons c xs ih =>
    obtain ⟨slot,bit⟩ := c
    by_cases h : slot%width=tile
    · have offset : (slot-tile)/width=slot/width := by rw [←h]; exact Nat.div_eq_sub_mod_div.symm
      simp only [loop,h,if_true,offset,Nat.and_two_pow_sub_one_eq_mod]
      rw [ih _ (Nat.mod_lt _ (Nat.two_pow_pos p))]
      simp only [moment,List.map_cons,List.sum_cons,h,if_true, Nat.mod_add_mod]
      have reduce (a b m : ℕ) : (v+(a%m+b))%m=(v+(a+b))%m := by
        rw [Nat.add_left_comm v (a%m) b,Nat.mod_add_mod,Nat.add_left_comm v a b]
      cases bit <;> simp [Nat.add_mod_mod,Nat.add_assoc, Nat.mod_add_mod,reduce]
    · simpa [loop,h,moment] using ih v hv

theorem source_value (tile width exponent p : ℕ) (xs : List (ℕ × Bool)) :
    (loop tile width exponent p xs 0 : ZMod (2^p)) =
      ∑ c ∈ (Finset.univ : Finset (Fin xs.length)),
        if (xs.get c).1%width=tile then
          (((xs.get c).1/width : ℕ) : ZMod (2^p))^exponent * ((xs.get c).2.toNat : ℕ)
        else 0 := by
  rw [loop_correct _ _ _ _ _ _ (Nat.two_pow_pos p),Nat.zero_add,ZMod.natCast_mod]
  unfold moment
  have hsum (f : ℕ × Bool → ℕ) :
      (xs.map f).sum = ∑ j : Fin xs.length, f (xs.get j) := by
    calc (xs.map f).sum = ((List.ofFn xs.get).map f).sum :=
           congrArg (fun ys => (ys.map f).sum) (List.ofFn_get xs).symm
         _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl
  rw [hsum]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

end ModeCount.SourceMoment
