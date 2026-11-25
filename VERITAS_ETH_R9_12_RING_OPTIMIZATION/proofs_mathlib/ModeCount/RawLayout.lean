import ModeCount.ConstructedChild
import ModeCount.Deformation
import ModeCount.ColumnTiles
import ModeCount.GridNormalization

namespace ModeCount.RawLayout
open Finset Polynomial Normalized Packet Deformation
open scoped Classical Polynomial

variable {E G P A : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype P] [DecidableEq P] [CommRing A]

variable (rg cg : E → G) (pkt : E → P) (sl : E → ℕ) (i : ℕ)

def label : E ⊕ E → G := Sum.elim rg cg
def halfPacket : E ⊕ E → P := Sum.elim pkt pkt
abbrev Cell (g : G) (k : P) := {e : {e // rg e = g} // pkt e.val = k}
abbrev Column (k : P) := {e // pkt e = k}

def residue (e : E) : Fin (2^(i+1)) := ⟨sl e % 2^(i+1), Nat.mod_lt _ (by positivity)⟩

/-- Tile keys are the occupied foreign (group, residue) pairs in this packet. -/
abbrev Tile (g : G) (k : P) := {l : G × Fin (2^(i+1)) //
  ∃ c : Column pkt k, cg c.val ≠ g ∧ (cg c.val,residue sl i c.val) = l}

def bucket (g : G) (k : P) (c : Column pkt k) : Option (Tile cg pkt sl i g k) :=
  if h : cg c.val = g then none else some ⟨_,c,h,rfl⟩

abbrev Local (g : G) (k : P) := {c : Column pkt k // bucket cg pkt sl i g k c = none}
abbrev Crossing (g : G) (k : P) (l : Tile cg pkt sl i g k) :=
  {c : Column pkt k // bucket cg pkt sl i g k c = some l}

omit [Fintype E] [DecidableEq E] [Fintype G] [Fintype P] [DecidableEq P] in
theorem local_group {g : G} {k : P} (c : Local cg pkt sl i g k) : cg c.val.val = g := by
  by_contra h
  simpa [bucket,h] using c.property

omit [Fintype E] [DecidableEq E] [Fintype G] [Fintype P] [DecidableEq P] in
theorem key {g : G} {k : P} {l : Tile cg pkt sl i g k}
    (c : Crossing cg pkt sl i g k l) : (cg c.val.val,residue sl i c.val.val) = l.val := by
  have h := c.property
  by_cases e : cg c.val.val = g
  · simp [bucket,e] at h
  · simpa [bucket,e,Subtype.ext_iff] using h

def rowRead (g : G) (k : P) (r : Cell rg pkt g k)
    (y : Bits (label rg cg) g) := y ⟨Sum.inl r.val.val,r.val.property⟩

def crossRead (g : G) (k : P) (l : Tile cg pkt sl i g k)
    (c : Crossing cg pkt sl i g k l) (y : Bits (label rg cg) l.val.1) : A :=
  bit (y ⟨Sum.inr c.val.val,congrArg Prod.fst (key cg pkt sl i c)⟩)

def offset (g : G) (k : P) (r : Cell rg pkt g k) (l : Tile cg pkt sl i g k) : ℤ :=
  (l.val.2.val:ℤ)-sl r.val.val

def colIndex (g : G) (k : P) (l : Tile cg pkt sl i g k) (c : Crossing cg pkt sl i g k l) : ℤ :=
  (sl c.val.val / 2^(i+1) : ℕ)

def localSum (S : Finset ℤ) (K : ℕ) (t : ℤ) (z invOdd : A)
    (g : G) (k : P) (r : Cell rg pkt g k) (y : Bits (label rg cg) g) : A :=
  ∑ c : Local cg pkt sl i g k,
    value S K t ((sl c.val.val:ℤ)-sl r.val.val) z invOdd *
      bit (y ⟨Sum.inr c.val.val,local_group cg pkt sl i c⟩)

def rawPoint (old : ∀ g, Bits (label rg cg) g → A) (S : Finset ℤ) (K : ℕ) (t : ℤ)
    (z invOdd : A) : A :=
  ∑ x : E ⊕ E → Bool, (∏ g, old g (groupBits (label rg cg) x g)) *
    ∏ r, selector (x (.inl r)) (∑ c : Column pkt (pkt r),
      value S K t ((sl c.val:ℤ)-sl r) z invOdd * bit (x (.inr c.val)))

/-- No supplied identity between row sums is needed. Each same-packet
column has exactly one local or occupied crossing address. -/
theorem raw_point_dense (old : ∀ g, Bits (label rg cg) g → A) (S : Finset ℤ)
    (K : ℕ) (t : ℤ) (z invOdd : A) :
    rawPoint rg cg pkt sl old S K t z invOdd =
    densePoint (label rg cg) (fun _ _ l => l.val.1) (colIndex cg pkt sl i)
      (crossRead rg cg pkt sl i) (rowRead rg cg pkt) (localSum rg cg pkt sl i S K t z invOdd)
      old S K i t z invOdd (offset rg cg pkt sl i) := by
  classical
  unfold rawPoint densePoint
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  congr 1
  let f := fun r : E => selector (x (.inl r)) (∑ c : Column pkt (pkt r),
    value S K t ((sl c.val:ℤ)-sl r) z invOdd * bit (x (.inr c.val)))
  change (∏ r, f r) = _
  rw [← Fintype.prod_fiberwise rg f]
  apply prod_congr rfl
  intro g _
  rw [← Fintype.prod_fiberwise (fun r : {e // rg e = g} => pkt r.val) (fun r => f r.val)]
  apply prod_congr rfl
  intro k _
  apply prod_congr rfl
  rintro ⟨⟨r,hr⟩,hk⟩ _
  subst k
  have row : (∑ c : Column pkt (pkt r), value S K t ((sl c.val:ℤ)-sl r) z invOdd * bit (x (.inr c.val))) =
      localSum rg cg pkt sl i S K t z invOdd g (pkt r) ⟨⟨r,hr⟩,rfl⟩ (groupBits (label rg cg) x g) +
      ∑ l : Tile cg pkt sl i g (pkt r), ∑ c : Crossing cg pkt sl i g (pkt r) l,
        value S K t ((l.val.2.val:ℤ)-sl r + 2^(i+1)*colIndex cg pkt sl i g (pkt r) l c) z invOdd *
          crossRead rg cg pkt sl i g (pkt r) l c (groupBits (label rg cg) x l.val.1) := by
    rw [← Fintype.sum_fiberwise (bucket cg pkt sl i g (pkt r))
      (fun c => value S K t ((sl c.val:ℤ)-sl r) z invOdd * bit (x (.inr c.val))), Fintype.sum_option]
    congr 1
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro c _
    have hres := congrArg (fun q : G × Fin (2^(i+1)) => q.2.val) (key cg pkt sl i c)
    change sl c.val.val % 2^(i+1) = l.val.2.val at hres
    have hj : (l.val.2.val:ℤ)+2^(i+1)*colIndex cg pkt sl i g (pkt r) l c = sl c.val.val := by
      unfold colIndex
      exact_mod_cast (hres ▸ Nat.mod_add_div (sl c.val.val) (2^(i+1)))
    rw [show (l.val.2.val:ℤ)-sl r+2^(i+1)*colIndex cg pkt sl i g (pkt r) l c =
      sl c.val.val-sl r by linarith]
    rfl
  unfold f
  rw [row]
  rfl



omit [Fintype E] [DecidableEq E] [Fintype G] [Fintype P] [DecidableEq P] in
/-- The canonical tiles inherit the crossing valuation from the orientation
of the actual row and the column that witnesses occupation of that tile. -/
theorem geometry {a : ℕ} (hi : i<a) (slots : ∀ e, sl e < 2^a)
    (orientation : ∀ r c, pkt r = pkt c → rg r ≠ cg c →
      sl r / 2^i % 2 = sl c / 2^i % 2) (j : ℤ) (g : G) (k : P)
    (r : Cell rg pkt g k) (l : Tile cg pkt sl i g k) :
    let d := offset rg cg pkt sl i g k r l
    let t := 2^i*(2*j+1)
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧
      ∀ c : Crossing cg pkt sl i g k l, d+2^(i+1)*colIndex cg pkt sl i g k l c ∈ S := by
  obtain ⟨c,hg,hkey⟩ := l.property
  have hs := congrArg (fun p : G × Fin (2^(i+1)) => p.2.val) hkey
  change sl c.val % 2^(i+1) = l.val.2.val at hs
  have same := orientation r.val.val c.val (r.property.trans c.property.symm)
    (by rw [r.val.property]; exact Ne.symm hg)
  have bitEq : sl r.val.val / 2^i % 2 = l.val.2.val / 2^i % 2 := by
    rw [same,← hs,pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have address (x : E) (h : sl x % 2^(i+1) = l.val.2.val) :
      l.val.2.val + 2^(i+1)*(sl x / 2^(i+1)) = sl x := h ▸ Nat.mod_add_div _ _
  have first := packet_geometry (k := j) (j := sl c.val / 2^(i+1)) hi (slots r.val.val) l.val.2.isLt
    (by rw [address c.val hs]; exact slots c.val) bitEq
  refine ⟨first.1,first.2.1,first.2.2.1,?_⟩
  intro x
  have he := congrArg (fun p : G × Fin (2^(i+1)) => p.2.val) (key cg pkt sl i x)
  exact (packet_geometry (k := j) (j := sl x.val.val / 2^(i+1)) hi (slots r.val.val) l.val.2.isLt
    (by rw [address x.val.val he]; exact slots x.val.val) bitEq).2.2.2

/-- The canonical partition and the filtered geometric mode expansion
compose directly at a point of the working coefficient ring. -/
theorem raw_children (old : ∀ g, Bits (label rg cg) g → A) (S : Finset ℤ)
    (K p w : ℕ) (t : ℤ) (z invOdd : A) (hp : (2:A)^p = 0) (hi : i<K) (hw : w≤K-i)
    (geom : ∀ g k (r : Cell rg pkt g k) (l : Tile cg pkt sl i g k),
      let d := offset rg cg pkt sl i g k r l
      t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧ ∀ c : Crossing cg pkt sl i g k l,
        d+2^(i+1)*colIndex cg pkt sl i g k l c ∈ S) :
    rawPoint rg cg pkt sl old S K t z invOdd =
    childSum (label rg cg) (fun _ _ l => l.val.1) (colIndex cg pkt sl i)
      (crossRead rg cg pkt sl i) (rowRead rg cg pkt) (localSum rg cg pkt sl i S K t z invOdd)
      old S K i p w t z invOdd (offset rg cg pkt sl i) :=
  (raw_point_dense rg cg pkt sl i old S K t z invOdd).trans
    (dense_point_children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi hw geom)

end ModeCount.RawLayout
