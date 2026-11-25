import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ModeCount.PacketEntries
import ModeCount.PacketChildren

namespace ModeCount.Packet
open Finset

variable {R E G P : Type*} [CommSemiring R] [Fintype E] [DecidableEq E]
    [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
    {Rows Tags : G → P → Type*} [∀ g k, Fintype (Rows g k)] [∀ g k, DecidableEq (Rows g k)]
    [∀ g k, Fintype (Tags g k)] [∀ g k, DecidableEq (Tags g k)]

abbrev Bits (label : E → G) (s : G) := {e // label e = s} → Bool
abbrev Tuple (Rows Tags : G → P → Type*) [∀ g k, Fintype (Rows g k)] (p : ℕ) :=
  ∀ g k, Powers (Rows g k) (Tags g k) p

/-- The finite index type after pruning is in bijection with the full
natural-exponent budget. This also includes admitted tuples whose extracted
coefficient is zero. -/
def budgetEquiv (p : ℕ) (w : ∀ g k, Tags g k → ℕ) (pos : ∀ g k z, 0 < w g k z) :
    {b : Tuple Rows Tags p // (∑ g, ∑ k, cost (w g k) (b g k)) < p} ≃
    {b : ∀ g k, Tags g k → ℕ // (∑ g, ∑ k, ∑ z, b g k z * w g k z) < p} where
  toFun b := ⟨fun g k z => (b.val g k z).val,b.property⟩
  invFun b := ⟨fun g k z => ⟨b.val g k z, by
    have h₁ := single_le_sum (f := fun l => b.val g k l * w g k l)
      (fun _ _ => Nat.zero_le _) (mem_univ z)
    have h₂ := single_le_sum (f := fun k => ∑ l, b.val g k l * w g k l)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
    have h₃ := single_le_sum (f := fun g => ∑ k, ∑ l, b.val g k l * w g k l)
      (fun _ _ => Nat.zero_le _) (mem_univ g)
    have hle := Nat.le_mul_of_pos_right (b.val g k z) (pos g k z)
    have h := b.property
    omega⟩,b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (label : E → G)
    (old : ∀ g, Bits label g → R)
    (entry : ∀ g k, Bits label g → Rows g k → Option (Tags g k) → R)
    (owner : ∀ g k, Tags g k → G)
    (linear : ∀ g k z, Bits label (owner g k z) → R)

def atSource (t s : G) (k : P) (z : Tags t k) (y : Bits label s) : R :=
  if h : owner t k z = s then linear t k z (h.symm ▸ y) else 1

private theorem sources (t : G) (k : P) (z : Tags t k) (x : E → Bool) :
    (∏ s, atSource label owner linear t s k z (groupBits label x s)) =
      linear t k z (groupBits label x (owner t k z)) := by
  rw [Finset.prod_eq_single (owner t k z)]
  · simp [atSource]
  · intro s _ hs
    simp [atSource, Ne.symm hs]
  · simp

/-- Direct evaluation with all affine rows reading the same global assignment. -/
def affinePoint : R :=
  ∑ x : E → Bool, ∏ g, old g (groupBits label x g) * ∏ k, ∏ r,
    (entry g k (groupBits label x g) r none + ∑ z,
      entry g k (groupBits label x g) r (some z) *
        linear g k z (groupBits label x (owner g k z)))

/-- Numerical contraction of one child. Each assignment ranges over the
retained wire occurrences. The product has one factor for each packet, even
when the packet has no local rows. -/
def childValue (p : ℕ) (b : Tuple Rows Tags p) (s : G) : R :=
  ∑ y : Bits label s, old s y * ∏ k,
    (coefficient p (entry s k y) (b s k) *
      ∏ t, ∏ z, atSource label owner linear t s k z y ^ (b t k z).val)

theorem point_children (base : R) (p : ℕ) (hp : base^p = 0)
    (weight : ∀ g k, Tags g k → ℕ)
    (hentry : ∀ g k y r z, base^(weight g k z) ∣ entry g k y r (some z)) :
    affinePoint label old entry owner linear =
      ∑ b ∈ univ.filter (fun b : Tuple Rows Tags p =>
        (∑ g, ∑ k, cost (weight g k) (b g k)) < p),
        ∏ s, childValue label old entry owner linear p b s := by
  classical
  let src := fun (t s : G) (k : P) (b : Powers (Rows t k) (Tags t k) p) (y : Bits label s) =>
    ∏ z, atSource label owner linear t s k z y ^ (b z).val
  have localExpansion (x : E → Bool) (g : G) (k : P) :
      (∏ r, (entry g k (groupBits label x g) r none + ∑ z,
        entry g k (groupBits label x g) r (some z) * linear g k z (groupBits label x (owner g k z)))) =
      ∑ b : Powers (Rows g k) (Tags g k) p, coefficient p (entry g k (groupBits label x g)) b *
        ∏ s, src g s k b (groupBits label x s) := by
    rw [expand p]
    apply sum_congr rfl
    intro b _
    congr 1
    dsimp [src]
    rw [prod_comm]
    refine prod_congr rfl fun z _ => ?_
    rw [Finset.prod_pow, sources]
  unfold affinePoint
  simp_rw [localExpansion]
  rw [packet_children label old (fun g k y b => coefficient p (entry g k y) b) src]
  change (∑ b : Tuple Rows Tags p, ∏ s, childValue label old entry owner linear p b s) = _
  symm
  apply Finset.sum_subset (filter_subset _ _)
  intro b _ hb
  have hh : p ≤ ∑ g, ∑ k, cost (weight g k) (b g k) := by simpa using hb
  apply zero_dvd_iff.mp
  rw [← hp]
  apply (pow_dvd_pow base hh).trans
  rw [← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro s _
  apply Finset.dvd_sum
  intro y _
  apply dvd_mul_of_dvd_right
  rw [← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro k _
  exact dvd_mul_of_dvd_left
    (coefficient_dvd base p (entry s k y) (weight s k) (hentry s k y) (b s k)) _

end ModeCount.Packet
