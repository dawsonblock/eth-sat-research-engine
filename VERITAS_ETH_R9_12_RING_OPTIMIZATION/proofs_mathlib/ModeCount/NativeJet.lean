import ModeCount.NativeProduct
import ModeCount.CreationCoordinates

namespace ModeCount.NativeJet
open Polynomial NativeProduct
open scoped Polynomial

abbrev Array2 := ℕ → ℕ → ℤ

/-- At every addition Ring.scalar_add masks each stored integer separately. -/
def addEntry (p k : ℕ) (v : Array2) (d : ℕ → ℤ) : Array2 := fun j =>
  if j = k then fun u => wideMask p (v j u + d u) else v j

def product (p e count ell : ℕ) (tap : ℕ → ℕ) (a b : Array2) : Array2 :=
  loop (fun i v => loop (fun j w =>
    addEntry p (i+j) w (native p e count tap (a i) (b j))) v (ell-i)) (fun _ _ => 0) ell

variable (p e count ell : ℕ) (tap : ℕ → ℕ)
local notation "F" => defining p e count tap
local notation "K" => AdjoinRoot F
local notation "Vpoly" => (X^ell : Polynomial K)

noncomputable def scalar (a : ℕ → ℤ) : K :=
  value ((AdjoinRoot.of F).comp (Int.castRingHom (ZMod (2^p)))) (AdjoinRoot.root F) e a

noncomputable def readJet (a : Array2) : Creation.RingUV F ell :=
  value (AdjoinRoot.of Vpoly) (AdjoinRoot.root Vpoly) ell (fun j => scalar p e count tap (a j))

private theorem coord_add (a b : ℕ → ℤ) :
    scalar p e count tap (fun u => wideMask p (a u + b u)) =
    scalar p e count tap a + scalar p e count tap b := by
  simp only [scalar, value, RingHom.comp_apply, wide_mask, map_add, add_mul, Finset.sum_add_distrib]

private theorem read_add (k : ℕ) (hk : k<ell) (v : Array2) (d : ℕ → ℤ) :
    readJet p e count ell tap (addEntry p k v d) = readJet p e count ell tap v +
    AdjoinRoot.of Vpoly (scalar p e count tap d) * (AdjoinRoot.root Vpoly)^k := by
  unfold readJet
  have h : (fun j => scalar p e count tap (addEntry p k v d j)) =
      addAt (fun j => scalar p e count tap (v j)) k (scalar p e count tap d) := by
    funext j
    by_cases hj : j=k
    · simp only [addEntry, addAt, hj, ite_true, coord_add]
    · simp [addEntry, addAt, hj]
  rw [h, value_addAt _ _ _ hk]

theorem jet_product (he : 0<e) (ht : ∀ j < count, tap j < e) (a b : Array2) :
    readJet p e count ell tap (product p e count ell tap a b) =
    readJet p e count ell tap a * readJet p e count ell tap b := by
  let read := readJet p e count ell tap
  let φ := AdjoinRoot.of Vpoly
  let θ := AdjoinRoot.root Vpoly
  let l := fun i => φ (scalar p e count tap (a i)) * θ^i
  let r := fun j => φ (scalar p e count tap (b j)) * θ^j
  let step := fun i j w => addEntry p (i+j) w (native p e count tap (a i) (b j))
  have row (i m : ℕ) (hm : i+m≤ell) (v : Array2) :
      read (loop (step i) v m) = read v + ∑ j ∈ Finset.range m, l i * r j := by
    induction m with
    | zero => simp [loop]
    | succ m ih =>
      rw [loop]
      change readJet p e count ell tap (addEntry _ _ _ _) = _
      rw [read_add _ _ _ _ _ _ (by omega)]
      change read (loop (step i) v m) + _ = _
      rw [ih (by omega), Finset.sum_range_succ, ← add_assoc]
      congr 1
      change φ (scalar p e count tap (native _ _ _ _ _ _)) * θ^(i+m) = l i*r m
      have h : scalar p e count tap (native p e count tap (a i) (b m)) =
          scalar p e count tap (a i)*scalar p e count tap (b m) := native_correct p e count he tap ht _ _
      rw [h, map_mul, pow_add]; dsimp [l,r]; ring
  have nilpotent : θ^ell=0 := by
    simpa only [map_pow, AdjoinRoot.mk_X] using AdjoinRoot.mk_self (f:=Vpoly)
  have total (n : ℕ) (hn : n≤ell) :
      read (loop (fun i v => loop (step i) v (ell-i)) (fun _ _ => 0) n) =
      (∑ i ∈ Finset.range n, l i) * read b := by
    induction n with
    | zero => simp [loop, read, readJet, scalar, value]
    | succ n ih =>
      rw [loop, row _ _ (by omega), ih (by omega), Finset.sum_range_succ, add_mul]
      congr 1
      change _ = l n * ∑ j ∈ Finset.range ell, r j
      rw [Finset.mul_sum]
      apply Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _))
      intro j _ hj
      have h : ell ≤ n+j := by simp only [Finset.mem_range] at hj; omega
      have vanish : θ^(n+j)=0 := by
        rw [show n+j=ell+(n+j-ell) by omega, pow_add, nilpotent, zero_mul]
      dsimp only [l,r]
      calc
        _ = (φ (scalar p e count tap (a n)) * φ (scalar p e count tap (b j))) *
            θ^(n+j) := by rw [pow_add]; ring
        _ = 0 := by rw [vanish, mul_zero]
  exact total ell le_rfl

end ModeCount.NativeJet
