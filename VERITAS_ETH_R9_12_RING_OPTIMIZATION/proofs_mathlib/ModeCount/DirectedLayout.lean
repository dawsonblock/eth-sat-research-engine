import ModeCount.RawLayout

namespace ModeCount.DirectedLayout
open Finset Normalized Packet Deformation RawLayout
open scoped Classical

/-- A packet labels its two orientations. Occurrences are distinct even when
their endpoints agree. Both labels may be equal in an inactive packet. -/
structure Layout (E P G : Type*) where
  packet : E → P
  slot : E → ℕ
  pair : P → Bool → G
  i : ℕ

variable {E P G A : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
  [Fintype G] [DecidableEq G] [CommRing A]

namespace Layout
variable (d : Layout E P G)

def orientation (x : ℕ) : Bool := decide (x/2^d.i%2=1)
def row (e : E) := d.pair (d.packet e) (d.orientation (d.slot e))
def col (e : E) := d.pair (d.packet e) (!(d.orientation (d.slot e)))
abbrev Slots := Fin (2^(d.i+1))
def target (k : P) (v : d.Slots) := d.pair k (d.orientation v.val)
def source (k : P) (v : d.Slots) := d.pair k (!(d.orientation v.val))

abbrev Tile (g : G) (k : P) := {v : d.Slots // d.target k v = g ∧ d.source k v ≠ g}
def address (e : E) : d.Slots := residue d.slot d.i e

theorem address_orientation (e : E) : d.orientation (d.address e).val = d.orientation (d.slot e) := by
  simp [orientation,address,residue,pow_succ,Nat.mod_mul_right_div_self]

def bucket (g : G) (k : P) (c : Column d.packet k) : Option (d.Tile g k) :=
  if h : d.target k (d.address c.val)=g ∧ d.source k (d.address c.val)≠g
  then some ⟨_,h⟩ else none

abbrev Near (g : G) (k : P) := {c : Column d.packet k // d.bucket g k c=none}
abbrev Far (g : G) (k : P) (v : d.Tile g k) := {c : Column d.packet k // d.bucket g k c=some v}

theorem owner_address (k : P) (c : Column d.packet k) :
    d.source k (d.address c.val) = d.col c.val := by
  simp [source,col,d.address_orientation,c.property]

theorem far_address {g : G} {k : P} {v : d.Tile g k} (c : d.Far g k v) :
    d.address c.val.val = v.val := by
  have h := c.property
  unfold bucket at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h)
  · contradiction

private theorem opposite {x y : Bool} (h : x≠y) : (!x)=y := by
  cases x <;> cases y <;> simp_all

theorem near_group {g : G} {k : P} (r : Cell d.row d.packet g k) (c : d.Near g k) :
    d.col c.val.val = g := by
  have rowKey : d.pair k (d.orientation (d.slot r.val.val)) = g := by
    simpa [row,r.property] using r.val.property
  have owner := d.owner_address k c.val
  by_contra h
  have neq : d.source k (d.address c.val.val)≠g := by rwa [owner]
  have tgt : d.target k (d.address c.val.val)=g := by
    unfold target
    by_cases same : d.orientation (d.address c.val.val) = d.orientation (d.slot r.val.val)
    · rwa [same]
    · exact False.elim (neq ((congrArg (d.pair k) (opposite same)).trans rowKey))
  simpa [bucket,tgt,neq] using c.property

abbrev BitsAt (g : G) := Bits (label d.row d.col) g
def farBit (g : G) (k : P) (v : d.Tile g k) (c : d.Far g k v)
    (y : d.BitsAt (d.source k v.val)) : A :=
  bit (y ⟨Sum.inr c.val.val, (d.owner_address k c.val).symm.trans
    (congrArg (d.source k) (d.far_address c))⟩)
def index (g : G) (k : P) (v : d.Tile g k) (c : d.Far g k v) : ℤ :=
  (d.slot c.val.val / 2^(d.i+1) : ℕ)
def delta (g : G) (k : P) (r : Cell d.row d.packet g k) (v : d.Tile g k) : ℤ :=
  (v.val.val:ℤ)-d.slot r.val.val

def nearSum (S : Finset ℤ) (K : ℕ) (t : ℤ) (z invOdd : A)
    (g : G) (k : P) (r : Cell d.row d.packet g k) (y : d.BitsAt g) : A :=
  ∑ c : d.Near g k, value S K t ((d.slot c.val.val:ℤ)-d.slot r.val.val) z invOdd *
    bit (y ⟨Sum.inr c.val.val,d.near_group r c⟩)

theorem position {g : G} {k : P} {v : d.Tile g k} (c : d.Far g k v) :
    (v.val.val:ℤ)+2^(d.i+1)*d.index g k v c = d.slot c.val.val := by
  have addr := congrArg Fin.val (d.far_address c)
  change d.slot c.val.val % 2^(d.i+1)=v.val.val at addr
  unfold index
  exact_mod_cast (addr ▸ Nat.mod_add_div (d.slot c.val.val) (2^(d.i+1)))

/-- The directed, padded slot partition gives exactly the original Cauchy
point. The fiber of an unoccupied direction is empty. -/
theorem directed_dense (old : ∀ g, d.BitsAt g → A) (S : Finset ℤ) (K : ℕ)
    (t : ℤ) (z invOdd : A) :
    rawPoint d.row d.col d.packet d.slot old S K t z invOdd =
      densePoint (label d.row d.col) (fun _ k v => d.source k v.val) d.index
        d.farBit (rowRead d.row d.col d.packet) (d.nearSum S K t z invOdd)
        old S K d.i t z invOdd d.delta := by
  classical
  unfold rawPoint densePoint
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  congr 1
  let f := fun r : E => selector (x (.inl r)) (∑ c : Column d.packet (d.packet r),
    value S K t ((d.slot c.val:ℤ)-d.slot r) z invOdd * bit (x (.inr c.val)))
  change (∏ r, f r) = _
  rw [← Fintype.prod_fiberwise d.row f]
  apply prod_congr rfl
  intro g _
  rw [← Fintype.prod_fiberwise (fun r : {e // d.row e = g} => d.packet r.val) (fun r => f r.val)]
  apply prod_congr rfl
  intro k _
  apply prod_congr rfl
  rintro ⟨⟨r,hr⟩,hk⟩ _
  subst k
  unfold f
  congr 1
  rw [← Fintype.sum_fiberwise (d.bucket g (d.packet r))
    (fun c => value S K t ((d.slot c.val:ℤ)-d.slot r) z invOdd * bit (x (.inr c.val))), Fintype.sum_option]
  congr 1
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro c _
  have h := d.position c
  dsimp [delta]
  rw [show (v.val.val:ℤ)-d.slot r+2^(d.i+1)*d.index g (d.packet r) v c =
      d.slot c.val.val-d.slot r by linarith]
  rfl

/-- The target bit agrees with every row in its group, even when the tile
contains no column. Choose j=0 for the geometry of the padded slot itself. -/
theorem geometry {a : ℕ} (hi : d.i<a) (within : ∀ e, d.slot e < 2^a)
    (j : ℤ) (g : G) (k : P) (r : Cell d.row d.packet g k) (v : d.Tile g k) :
    let diff := d.delta g k r v
    let t := 2^d.i*(2*j+1)
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    t-diff ≠ 0 ∧ val2 (t-diff) ≤ d.i ∧ diff ∈ S ∧
      ∀ c : d.Far g k v, diff+2^(d.i+1)*d.index g k v c ∈ S := by
  have rowKey : d.pair k (d.orientation (d.slot r.val.val))=g := by
    simpa [row,r.property] using r.val.property
  have bitEq : d.orientation (d.slot r.val.val) = d.orientation v.val.val := by
    by_contra h
    exact v.property.2 ((congrArg (d.pair k) (opposite (Ne.symm h))).trans rowKey)
  have eq : d.slot r.val.val / 2^d.i % 2 = v.val.val / 2^d.i % 2 := by
    unfold orientation at bitEq
    have one := decide_eq_decide.mp bitEq
    omega
  have bound : v.val.val < 2^a := v.val.isLt.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have first := packet_geometry (k:=j) (j:=0) hi (within r.val.val) v.val.isLt (by simpa using bound) eq
  refine ⟨first.1,first.2.1,first.2.2.1,?_⟩
  intro c
  have pos := d.position c
  have addr : v.val.val+2^(d.i+1)*(d.slot c.val.val/2^(d.i+1)) = d.slot c.val.val := by
    unfold index at pos
    exact_mod_cast pos
  exact (packet_geometry (k:=j) (j:=d.slot c.val.val/2^(d.i+1)) hi (within r.val.val)
    v.val.isLt (by rw [addr]; exact within c.val.val) eq).2.2.2

/-- At every signed grid sample the full directed padding computes the raw
parent value. This uses actual column fibers and proves crossing geometry
also for the padded directions with no witness. -/
theorem directed_children {a : ℕ} (hi : d.i<a) (within : ∀ e, d.slot e < 2^a)
    (j : ℤ) (p w : ℕ) (hw : w≤a+1-d.i) (hp : (2:A)^p=0)
    (old : ∀ g, d.BitsAt g → A) (z invOdd : A) :
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    let t := 2^d.i*(2*j+1)
    rawPoint d.row d.col d.packet d.slot old S (a+1) t z invOdd =
      childSum (label d.row d.col) (fun _ k v => d.source k v.val) d.index
        d.farBit (rowRead d.row d.col d.packet) (d.nearSum S (a+1) t z invOdd)
        old S (a+1) d.i p w t z invOdd d.delta := by
  dsimp only
  exact (d.directed_dense _ _ _ _ _ _).trans
    (dense_point_children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (by omega) hw (d.geometry hi within j))

end Layout
end ModeCount.DirectedLayout
