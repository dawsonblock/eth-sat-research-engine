import Mathlib.Tactic

namespace ModeCount.TannerDistance
open Finset

/-- A lower bound on each occupied vertex load, counted using individual
edge identities. Summing counts includes parallel edges without collision. -/
theorem occupied_load {E V : Type*} [DecidableEq V] (s : Finset E) (v : E → V)
    (d L : ℕ) (localCode : ∀ u∈s.image v, d ≤ L*(s.filter (fun e => v e=u)).card) :
    d*(s.image v).card ≤ L*s.card := by
  have h := Finset.sum_le_sum localCode
  rw [←Finset.mul_sum,←Finset.card_eq_sum_card_image] at h
  simpa [Nat.mul_comm] using h

/-- The mixing estimate can be weakened by replacing sqrt(|U||V|) with
max(|U|,|V|). This eliminates real arithmetic from the distance gate. -/
theorem mixing_distance (d q L U V w : ℕ) (hd : 0<d) (hL : 0<L) (hw : 0<w)
    (left : d*U ≤ L*w) (right : d*V ≤ L*w)
    (mix : 2*L*q*w ≤ 2*L*d*U*V + d*q*max U V) : q*d ≤ 2*L^2*w := by
  have bigger : d*max U V ≤ L*w := by rcases le_total U V with h|h <;> simp_all
  have err := Nat.mul_le_mul_right q bigger
  have prod := Nat.mul_le_mul left right
  have half : L*q*w ≤ 2*L*d*U*V := by nlinarith
  have scaled := Nat.mul_le_mul_left d half
  have scaledProd := Nat.mul_le_mul_left (2*L) prod
  have h : (L*w)*(q*d) ≤ (L*w)*(2*L^2*w) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hL hw)

/-- Nonempty shortened edge words which pass the local code have the
distance required by greedy hashing. The edge set may be any subset of
the original ports, provided its declared count fits in q*d. -/
theorem shortened {E R C : Type*} [DecidableEq R] [DecidableEq C]
    (all used : Finset E) (row : E → R) (col : E → C) (subset : used ⊆ all)
    (nonzero : used.Nonempty) (m d q B mu : ℕ) (room : m ≤ q*d) (hd : 0<d)
    (hB : 0<B) (hmu : 0<mu)
    (left : ∀ u∈used.image row, d ≤ (100*B*mu)*(used.filter (fun e => row e=u)).card)
    (right : ∀ u∈used.image col, d ≤ (100*B*mu)*(used.filter (fun e => col e=u)).card)
    (mixing : ∀ (U : Finset R) (V : Finset C),
      2*(100*B*mu)*q*(all.filter (fun e => row e∈U ∧ col e∈V)).card ≤
        2*(100*B*mu)*d*U.card*V.card + d*q*max U.card V.card) :
    m ≤ (20000*B^2*mu^2)*used.card := by
  let U := used.image row
  let V := used.image col
  have inside : used ⊆ all.filter (fun e => row e∈U ∧ col e∈V) := by
    intro e he
    exact mem_filter.mpr ⟨subset he,mem_image_of_mem _ he,mem_image_of_mem _ he⟩
  have mix := (Nat.mul_le_mul_left _ (card_le_card inside)).trans (mixing U V)
  have bound := mixing_distance d q (100*B*mu) U.card V.card used.card hd (by positivity)
    (card_pos.mpr nonzero) (occupied_load _ _ _ _ left) (occupied_load _ _ _ _ right) mix
  exact (room.trans bound).trans_eq (by ring)

end ModeCount.TannerDistance
