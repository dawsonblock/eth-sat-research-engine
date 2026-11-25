import ModeCount.PacketOrdinal
import ModeCount.OrderedPoint

namespace ModeCount.PacketOrdinal
open CanonicalPacket PythonPacketSlot DirectedLayout.Layout RawLayout Packet

/-- Equality compared by the directed sample checker for a fixed layout. -/
def sampleAgreement {E A : Type*} [Fintype E] [DecidableEq E] [CommRing A]
    {q r : ℕ} (d : DirectedLayout.Layout E (Fin q) (Fin r))
    {V : Fin r → Type*} [∀ g,Fintype (V g)]
    (vertex : ∀ g, {e // label d.row d.col e=g} → V g)
    (entry : ∀ g v, ({e // vertex g e=v} → Bool) → A)
    (a : ℕ) (j : ℤ) (p w : ℕ) (hw : 0<w) (z invOdd : A) : Prop :=
  let S := Finset.Ico (-(2:ℤ)^a) (2^a)
  let t := 2^d.i*(2*j+1)
  accumulate (fun pos g => (d.paddedChild vertex entry S (a+1) p w t z invOdd
    ((d.positions p w hw).symm pos).val g).contract) =
  networkSample d.row d.col d.packet d.slot d.i vertex entry S (a+1) p w t z invOdd

def exactAt {E : Type*} [Fintype E] [DecidableEq E] {q r : ℕ}
    (d : DirectedLayout.Layout E (Fin q) (Fin r)) (a : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] (V : Fin r → Type) [∀ g,Fintype (V g)]
    (vertex : ∀ g, {e // label d.row d.col e=g} → V g)
    (entry : ∀ g v, ({e // vertex g e=v} → Bool) → A)
    (j : ℤ) (p w : ℕ) (hw : 0<w), w≤a+1-d.i → (2:A)^p=0 → ∀ z invOdd,
    sampleAgreement d vertex entry a j p w hw z invOdd

private theorem at_of_geometry {E : Type*} [Fintype E] [DecidableEq E] {q r a : ℕ}
    (d : DirectedLayout.Layout E (Fin q) (Fin r)) (hi : d.i<a) (within : ∀ e,d.slot e<2^a) :
    exactAt d a := by
  intro A _ V _ vertex entry j p w hw bound nilpotent z invOdd
  exact d.ordered_refines_network_sample vertex entry hi within j p w hw bound nilpotent z invOdd

section
variable {m r a H : ℕ} [NeZero r] (xs : Fin m → List Pair)
    (width : ∀ e,(xs e).length=a)
    (alphabet : ∀ e v,v∈xs e → v.1<r ∧ v.2<r) (aligned : 2^a∣H)
    (bounds : ∀ e,(bucket xs (xs e)).length≤H) (i : Fin a)

def fromBuckets : DirectedLayout.Layout (Fin m) (Fin (keys r a H).length) (Fin r) := layout xs (offset xs) (fun e => mem_key (xs e) (width e) (alphabet e)
  aligned ((offset_in_class xs e).trans_le (bounds e))) i

local notation "d" => fromBuckets xs width alphabet aligned bounds i

theorem slot_within (e : Fin m) : (d).slot e<2^a := by
  change PythonPacketSlot.encode (xs e) _ 0 0 0 < 2^a
  simpa [width] using slot_bound (xs e) (offset xs e%copies (xs e)) 0 0 0 (by decide)

theorem endpoint_labels (e : Fin m) :
    let v := (xs e).get ⟨i.val,by rw [width]; exact i.isLt⟩
    (d).row e=Fin.ofNat r v.1 ∧ (d).col e=Fin.ofNat r v.2 :=
  layout_labels xs (offset xs) _ width i e

/-- All local evaluations using the enumerated keys and real bucket offsets
satisfy the directed numerical identity. -/
theorem packed_point : exactAt (d) a :=
  at_of_geometry (d) i.isLt (slot_within xs width alphabet aligned bounds i)

end
end ModeCount.PacketOrdinal
