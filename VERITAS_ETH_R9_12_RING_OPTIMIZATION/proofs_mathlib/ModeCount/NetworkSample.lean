import ModeCount.RawLayout

namespace ModeCount.RawLayout
open Finset Packet Normalized Deformation
open scoped Classical

variable {E G P A : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype P] [DecidableEq P] [CommRing A]
variable (rg cg : E → G) (pkt : E → P) (sl : E → ℕ) (i : ℕ)

abbrev CellBits (g : G) (k : P) :=
  {e : {e // label rg cg e = g} // halfPacket pkt e.val = k} → Bool

def cellRow (g : G) (k : P) (r : Cell rg pkt g k) (y : CellBits rg cg pkt g k) :=
  y ⟨⟨.inl r.val.val,r.val.property⟩,r.property⟩

def cellCross (g : G) (k : P) (l : Tile cg pkt sl i g k) (c : Crossing cg pkt sl i g k l)
    (y : CellBits rg cg pkt l.val.1 k) : A :=
  bit (y ⟨⟨.inr c.val.val,congrArg Prod.fst (key cg pkt sl i c)⟩,c.val.property⟩)

def cellLocal (S : Finset ℤ) (K : ℕ) (t : ℤ) (z invOdd : A) (g : G) (k : P)
    (r : Cell rg pkt g k) (y : CellBits rg cg pkt g k) : A :=
  ∑ c : Local cg pkt sl i g k, value S K t ((sl c.val.val:ℤ)-sl r.val.val) z invOdd *
    bit (y ⟨⟨.inr c.val.val,local_group cg pkt sl i c⟩,c.val.property⟩)

abbrev Tuples (p w : ℕ) := Tuple (Cell rg pkt) (fun g k => Tile cg pkt sl i g k × Fin (p-w)) p

noncomputable def retained (p w : ℕ) := univ.filter (fun b : Tuples rg cg pkt sl i p w =>
    (∑ g, ∑ k, Packet.cost (fun tag => w+tag.2.val) (b g k)) < p)

variable {V : G → Type*} [∀ g, Fintype (V g)]
    (vertex : ∀ g, {e // label rg cg e = g} → V g)
    (entry : ∀ g v, ({e // vertex g e = v} → Bool) → A)

noncomputable def networkSampleWith (evaluate : ∀ g, (∀ k, CellBits rg cg pkt g k → A) → A) (S : Finset ℤ) (K p w : ℕ) (t : ℤ) (z invOdd : A) : A :=
  let entries := fun g k y r => rowTerm S K i p w t z invOdd (offset rg cg pkt sl i g k r)
    (cellRow rg cg pkt g k r y) (cellLocal rg cg pkt sl i S K t z invOdd g k r y)
  let owners := fun g k (tag : Tile cg pkt sl i g k × Fin (p-w)) => tag.1.val.1
  let forms := fun g k (tag : Tile cg pkt sl i g k × Fin (p-w)) (y : CellBits rg cg pkt (owners g k tag) k) =>
    ∑ c : Crossing cg pkt sl i g k tag.1,
      (colIndex cg pkt sl i g k tag.1 c : A)^tag.2.val * cellCross rg cg pkt sl i g k tag.1 c y
  ∑ b ∈ retained rg cg pkt sl i p w, ∏ g,
      evaluate g (constructChild (label rg cg) (halfPacket pkt) vertex entry entries owners forms p b g).packetEntry

noncomputable def networkSample (S : Finset ℤ) (K p w : ℕ) (t : ℤ) (z invOdd : A) : A :=
  networkSampleWith rg cg pkt sl i vertex entry (fun g recipe =>
    (ChildNetwork.mk (vertex g) (fun e => halfPacket pkt e.val) (entry g) recipe).contract) S K p w t z invOdd

set_option maxHeartbeats 1000000 in
theorem network_sample_exact (S : Finset ℤ) (K p w : ℕ) (t : ℤ) (z invOdd : A)
    (hp : (2:A)^p = 0) (hi : i<K) (hw : w≤K-i)
    (geom : ∀ g k (r : Cell rg pkt g k) (l : Tile cg pkt sl i g k),
      let d := offset rg cg pkt sl i g k r l
      t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧ ∀ c : Crossing cg pkt sl i g k l,
        d+2^(i+1)*colIndex cg pkt sl i g k l c ∈ S) :
    rawPoint rg cg pkt sl (oldProduct (label rg cg) vertex entry) S K t z invOdd =
      networkSample rg cg pkt sl i vertex entry S K p w t z invOdd := by
  rw [raw_point_dense rg cg pkt sl i]
  have h := dense_network_children (Rows := Cell rg pkt) (Tiles := Tile cg pkt sl i)
    (Cols := Crossing cg pkt sl i) (A := A) (label rg cg) (halfPacket pkt) vertex entry
    (fun _ _ l => l.val.1) (colIndex cg pkt sl i) (cellCross rg cg pkt sl i)
    (cellRow rg cg pkt) (cellLocal rg cg pkt sl i S K t z invOdd)
    (offset rg cg pkt sl i) S K i p w t z invOdd hp hi hw geom
  exact h

end ModeCount.RawLayout
