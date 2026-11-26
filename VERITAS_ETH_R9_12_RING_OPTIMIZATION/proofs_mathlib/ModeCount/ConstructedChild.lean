import ModeCount.DensePoint
import ModeCount.PacketChoiceCost

namespace ModeCount.Packet
open Finset

/-- Local tensor entries read assignments only at their own port occurrences. -/
def partitionBits {E I : Type*} (endpoint : E → I) (v : I) (bits : E → Bool) :
    {e // endpoint e = v} → Bool := fun e => bits e.val

structure ChildNetwork (E V P R : Type*) where
  vertex : E → V
  packet : E → P
  oldEntry : ∀ v, ({e // vertex e = v} → Bool) → R
  packetEntry : ∀ k, ({e // packet e = k} → Bool) → R

def ChildNetwork.contract {E V P R : Type*} [CommSemiring R] [Fintype E] [DecidableEq E]
    [Fintype V] [Fintype P] (H : ChildNetwork E V P R) : R :=
  ∑ bits : E → Bool, (∏ v, H.oldEntry v (partitionBits H.vertex v bits)) *
    ∏ k, H.packetEntry k (partitionBits H.packet k bits)

variable {E G P R : Type*} [CommSemiring R] [Fintype E] [DecidableEq E]
    [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
    {V : G → Type*} [∀ g, Fintype (V g)]
    {Rows Tags : G → P → Type*} [∀ g k, Fintype (Rows g k)] [∀ g k, DecidableEq (Rows g k)]
    [∀ g k, Fintype (Tags g k)] [∀ g k, DecidableEq (Tags g k)]
    (label : E → G) (packet : E → P)
    (vertex : ∀ g, {e // label e = g} → V g)
    (oldTensor : ∀ g v, ({e // vertex g e = v} → Bool) → R)
    (entries : ∀ g k, ({e : {e // label e = g} // packet e.val = k} → Bool) →
      Rows g k → Option (Tags g k) → R)
    (owner : ∀ g k, Tags g k → G)
    (forms : ∀ g k z, ({e : {e // label e = owner g k z} // packet e.val = k} → Bool) → R)

def oldProduct (g : G) (bits : Bits label g) :=
  ∏ v, oldTensor g v (partitionBits (vertex g) v bits)

private def packetSource (t s : G) (k : P) (z : Tags t k)
    (y : {e : {e // label e = s} // packet e.val = k} → Bool) : R :=
  if h : owner t k z = s then forms t k z (h.symm ▸ y) else 1

/-- Construct both endpoints and both tensor families. A packet with no
incident wires still has a tensor on the unique empty assignment. -/
noncomputable def constructChild (p : ℕ) (b : Tuple Rows Tags p) (s : G) :
    ChildNetwork {e // label e = s} (V s) P R where
  vertex := vertex s
  packet := fun e => packet e.val
  oldEntry := oldTensor s
  packetEntry := fun k y => rowChoices (b s k) (entries s k y) *
    ∏ t, ∏ z, packetSource label packet owner forms t s k z y ^ (b t k z).val

def cellBits (g : G) (k : P) (y : Bits label g) :=
  partitionBits (fun e : {e // label e = g} => packet e.val) k y

theorem constructed_contract (p : ℕ) (b : Tuple Rows Tags p) (s : G) :
    (constructChild label packet vertex oldTensor entries owner forms p b s).contract =
      childValue label (oldProduct label vertex oldTensor)
        (fun g k y => entries g k (cellBits label packet g k y)) owner
        (fun g k z y => forms g k z (cellBits label packet (owner g k z) k y)) p b s := by
  classical
  apply sum_congr rfl
  intro bits _
  congr 1
  apply prod_congr rfl
  intro k _
  dsimp only [constructChild, cellBits]
  rw [rowChoices_eq]
  congr 1
  apply prod_congr rfl
  intro t _
  apply prod_congr rfl
  intro z _
  by_cases h : owner t k z = s
  · subst s; rfl
  · simp [constructChild,packetSource,atSource,h]

/-- Precision-filtered reduction with the right hand side literally an
ordinary incidence-network contraction, including parallel edges. -/
theorem network_children (base : R) (p : ℕ) (hp : base^p = 0)
    (weight : ∀ g k, Tags g k → ℕ)
    (hd : ∀ g k y r z, base^(weight g k z) ∣ entries g k y r (some z)) :
    affinePoint label (oldProduct label vertex oldTensor)
      (fun g k y => entries g k (cellBits label packet g k y)) owner
      (fun g k z y => forms g k z (cellBits label packet (owner g k z) k y)) =
    ∑ b ∈ univ.filter (fun b : Tuple Rows Tags p =>
      (∑ g, ∑ k, cost (weight g k) (b g k)) < p), ∏ s,
        (constructChild label packet vertex oldTensor entries owner forms p b s).contract := by
  simp_rw [constructed_contract]
  exact point_children _ _ _ _ _ base p hp weight fun g k y => hd g k _

section Cauchy
variable {A : Type*} [CommRing A] {Tiles : G → P → Type*}
    [∀ g k, Fintype (Tiles g k)] [∀ g k, DecidableEq (Tiles g k)]
    {Cols : ∀ g k, Tiles g k → Type*} [∀ g k l, Fintype (Cols g k l)]
    (oldA : ∀ g v, ({e // vertex g e = v} → Bool) → A)
    (sourceGroup : ∀ g k, Tiles g k → G)
    (index : ∀ g k l, Cols g k l → ℤ)
    (column : ∀ g k l, Cols g k l →
      ({e : {e // label e = sourceGroup g k l} // packet e.val = k} → Bool) → A)
    (bit : ∀ g k, Rows g k → ({e : {e // label e = g} // packet e.val = k} → Bool) → Bool)
    (localValue : ∀ g k, Rows g k → ({e : {e // label e = g} // packet e.val = k} → Bool) → A)
    (offset : ∀ g k, Rows g k → Tiles g k → ℤ)

/-- The normalized dense parent point and a product of actual bipartite
child networks over the retained wire identities. There is no numerical
hypothesis on a child contraction or on a packet coefficient. -/
theorem dense_network_children (S : Finset ℤ) (K i p w : ℕ) (t : ℤ) (z invOdd : A)
    (hp : (2:A)^p = 0) (hi : i<K) (hw : w ≤ K-i)
    (geometry : ∀ g k r l, let d := offset g k r l
      t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧ ∀ c, d+2^(i+1)*index g k l c ∈ S) :
    let liftCol := fun g k l c y => column g k l c (cellBits label packet (sourceGroup g k l) k y)
    let liftBit := fun g k r y => bit g k r (cellBits label packet g k y)
    let liftLocal := fun g k r y => localValue g k r (cellBits label packet g k y)
    let entries := fun g k y r => rowTerm S K i p w t z invOdd (offset g k r) (bit g k r y) (localValue g k r y)
    let owners := fun g k (tag : TileModes Tiles (p-w) g k) => sourceGroup g k tag.1
    let forms := fun g k (tag : TileModes Tiles (p-w) g k) y =>
      ∑ c : Cols g k tag.1, (index g k tag.1 c : A)^tag.2.val * column g k tag.1 c y
    densePoint label sourceGroup index liftCol liftBit liftLocal (oldProduct label vertex oldA)
      S K i t z invOdd offset =
    ∑ b ∈ univ.filter (fun b : Tuple Rows (TileModes Tiles (p-w)) p =>
      (∑ g, ∑ k, cost (fun tag => w+tag.2.val) (b g k)) < p),
      ∏ s, (constructChild label packet vertex oldA entries owners forms p b s).contract := by
  dsimp only
  rw [dense_point_children (p := p) (w := w) (hp := hp) (hi := hi) (hw := hw) (geometry := geometry)]
  simp_rw [constructed_contract]
  rfl

open Polynomial
open scoped Polynomial

/-- Newton reconstruction using contracting bipartite networks at each grid
point. Grid length is checked against the row and root counts. -/
theorem network_jets [Nontrivial A] (S : Finset ℤ) (K i p w : ℕ) (t : ℤ) (invOdd : A)
    (loc : ∀ g k, Rows g k → ({e : {e // label e = g} // packet e.val = k} → Bool) → A[X])
    (locDegree : ∀ g k r y, (loc g k r y).natDegree ≤ S.card-1)
    (xs : List A) (units : xs.Pairwise (fun x y => IsUnit (x-y)))
    (capacity : (∑ g, ∑ k, Fintype.card (Rows g k) * (S.card-1)) < xs.length)
    (hp : (2:A)^p = 0) (hi : i<K) (hw : w ≤ K-i)
    (geometry : ∀ g k r l, let d := offset g k r l
      t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧ ∀ c, d+2^(i+1)*index g k l c ∈ S) :
    let liftCol := fun g k l c y => column g k l c (cellBits label packet (sourceGroup g k l) k y)
    let liftBit := fun g k r y => bit g k r (cellBits label packet g k y)
    let liftLoc := fun g k r y => loc g k r (cellBits label packet g k y)
    let owners := fun g k (tag : TileModes Tiles (p-w) g k) => sourceGroup g k tag.1
    let forms := fun g k (tag : TileModes Tiles (p-w) g k) y =>
      ∑ c : Cols g k tag.1, (index g k tag.1 c : A)^tag.2.val * column g k tag.1 c y
    let sample := fun x : A =>
      let entries := fun g k y r => rowTerm S K i p w t x invOdd (offset g k r) (bit g k r y) ((loc g k r y).eval x)
      ∑ b ∈ univ.filter (fun b : Tuple Rows (TileModes Tiles (p-w)) p =>
        (∑ g, ∑ k, cost (fun tag => w+tag.2.val) (b g k)) < p),
        ∏ s, (constructChild label packet vertex oldA entries owners forms p b s).contract
    PointInterpolation.newton sample xs =
      pointPolynomial label sourceGroup index liftCol liftBit (oldProduct label vertex oldA)
        S K i t invOdd offset liftLoc := by
  dsimp only
  apply PointInterpolation.newton_exact _ _ _ units
  · intro x _
    rw [eval_pointPolynomial]
    exact (dense_network_children label packet vertex oldA sourceGroup index column bit
      (fun g k r y => (loc g k r y).eval x) offset S K i p w t x invOdd hp hi hw geometry).symm
  · apply degree_le_natDegree.trans_lt
    exact_mod_cast (point_degree _ _ _ _ _ _ S K i t invOdd offset _
      (fun g k r y => locDegree g k r _) (fun g k r l c => (geometry g k r l).2.2.2 c)).trans_lt capacity

end Cauchy
end ModeCount.Packet
