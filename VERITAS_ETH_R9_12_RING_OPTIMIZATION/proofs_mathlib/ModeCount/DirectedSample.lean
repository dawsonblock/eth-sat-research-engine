import ModeCount.DirectedStream
import ModeCount.NetworkSample

namespace ModeCount.DirectedLayout.Layout
open Packet RawLayout Finset Normalized Deformation PythonOdometer
open scoped Classical

variable {E G A : Type*} {q : ℕ} [Fintype E] [DecidableEq E] [Fintype G]
  [DecidableEq G] [CommRing A] (d : Layout E (Fin q) G)

private abbrev Tag (p w : ℕ) := TileModes d.Tile (p-w)
private abbrev Beta (p w : ℕ) := Tuple (Cell d.row d.packet) (d.Tag p w) p
private abbrev admissible (p w : ℕ) (b : d.Beta p w) :=
  (∑ g, ∑ k, Packet.cost (fun tag => w+tag.2.val) (b g k))<p

def streamWeights (p w : ℕ) :=
  List.ofFn (fun j => w+(d.decode (p-w) j).2.2.2.val)

theorem weights_match (p w : ℕ) :
    d.streamWeights p w = weights (d.active.length * 2^(d.i+1)) w p := by
  apply List.ext_getElem
  · simp [streamWeights,weights,Nat.mul_comm]
  · intro j hj hj'
    simp [streamWeights,weights,slotWeight_eq,exponent,Nat.add_comm]

noncomputable def positions (p w : ℕ) (hw : 0<w) :
    {b : d.Beta p w // d.admissible p w b} ≃ Fin (enum (d.streamWeights p w) p).length :=
  (groupedEquiv (d.decode (p-w)) (fun _ _ tag => w+tag.2.val)
    (fun _ _ _ => hw.trans_le (Nat.le_add_right _ _)) p).trans
    (List.Nodup.getEquiv _ (nodup_enum _ _)).symm

/-- At this position, the yielded vector's j-th coordinate is the exponent
of the dependent tag obtained by the two divmod operations on j. -/
theorem vector_at_position (p w : ℕ) (hw : 0<w) (b : {b : d.Beta p w // d.admissible p w b}) :
    (enum (d.streamWeights p w) p).get (d.positions p w hw b) =
      List.ofFn (fun j => let t := d.decode (p-w) j; (b.val t.1 t.2.1 t.2.2).val) := by
  let eqv := groupedEquiv (Rows:=Cell d.row d.packet) (d.decode (p-w)) (fun _ _ tag => w+tag.2.val)
    (fun _ _ _ => hw.trans_le (Nat.le_add_right _ _)) p
  exact congrArg Subtype.val ((List.Nodup.getEquiv _ (nodup_enum _ _)).apply_symm_apply (eqv b))

private def packetRead (g : G) (k : Fin q) (v : d.Tile g k) (c : d.Far g k v)
    (y : CellBits d.row d.col d.packet (d.source k v.val) k) : A :=
  bit (y ⟨⟨.inr c.val.val,(d.owner_address k c.val).symm.trans
    (congrArg (d.source k) (d.far_address c))⟩,c.val.property⟩)

private def packetLocal (S : Finset ℤ) (K : ℕ) (t : ℤ) (z invOdd : A)
    (g : G) (k : Fin q) (r : Cell d.row d.packet g k) (y : CellBits d.row d.col d.packet g k) : A :=
  ∑ c : d.Near g k, value S K t ((d.slot c.val.val:ℤ)-d.slot r.val.val) z invOdd *
    bit (y ⟨⟨.inr c.val.val,d.near_group r c⟩,c.val.property⟩)

variable {V : G → Type*} [∀ g,Fintype (V g)]
    (vertex : ∀ g, {e // label d.row d.col e = g} → V g)
    (entry : ∀ g v, ({e // vertex g e = v} → Bool) → A)

noncomputable def paddedChild (S : Finset ℤ) (K p w : ℕ) (t : ℤ) (z invOdd : A)
    (b : d.Beta p w) (s : G) :=
  let entries := fun g k y r => rowTerm S K d.i p w t z invOdd (d.delta g k r)
    (cellRow d.row d.col d.packet g k r y) (d.packetLocal S K t z invOdd g k r y)
  let owners := fun g k (tag : d.Tag p w g k) => d.source k tag.1.val
  let forms := fun g k (tag : d.Tag p w g k) y =>
    ∑ c : d.Far g k tag.1, (d.index g k tag.1 c:A)^tag.2.val * d.packetRead g k tag.1 c y
  constructChild (label d.row d.col) (halfPacket d.packet) vertex entry entries owners forms p b s

/-- The raw parent sample equals the sum in actual emitted-vector position
order, with each term a product of constructed bipartite network contractions. -/
theorem stream_contraction {a : ℕ} (hi : d.i<a) (within : ∀ e, d.slot e<2^a)
    (j : ℤ) (p w : ℕ) (hw : 0<w) (rangeW : w≤a+1-d.i) (hp : (2:A)^p=0)
    (z invOdd : A) :
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    let t := 2^d.i*(2*j+1)
    rawPoint d.row d.col d.packet d.slot (oldProduct (label d.row d.col) vertex entry) S (a+1) t z invOdd =
      ∑ pos : Fin (enum (d.streamWeights p w) p).length, ∏ s,
        (d.paddedChild vertex entry S (a+1) p w t z invOdd ((d.positions p w hw).symm pos).val s).contract := by
  classical
  dsimp only
  rw [d.directed_dense]
  have h := dense_network_children (Rows:=Cell d.row d.packet) (Tiles:=d.Tile)
    (Cols:=d.Far) (A:=A) (label d.row d.col) (halfPacket d.packet) vertex entry
    (fun _ k v => d.source k v.val) d.index d.packetRead (cellRow d.row d.col d.packet)
    (d.packetLocal (Finset.Ico (-(2:ℤ)^a) (2^a)) (a+1) (2^d.i*(2*j+1)) z invOdd) d.delta
    (Finset.Ico (-(2:ℤ)^a) (2^a)) (a+1) d.i p w (2^d.i*(2*j+1)) z invOdd hp (by omega) rangeW
    (d.geometry hi within j)
  refine h.trans ?_
  change (∑ b ∈ univ.filter (d.admissible p w), ∏ s, (d.paddedChild vertex entry _ _ _ _ _ _ _ b s).contract) = _
  rw [Finset.sum_subtype _ (p:=d.admissible p w) (by simp) _]
  exact Fintype.sum_equiv (d.positions p w hw) _ _ (by intro b; simp)

end ModeCount.DirectedLayout.Layout
