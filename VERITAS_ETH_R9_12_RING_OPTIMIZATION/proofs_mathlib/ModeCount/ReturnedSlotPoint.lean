import ModeCount.ProducedBuckets
import ModeCount.SourceChildSample
import ModeCount.SourcePointRun

namespace ModeCount.ReturnedSlotPoint
open PacketOrdinal RawLayout DirectedLayout Finset Packet Deformation PythonOdometer WholeWord

variable {R C V A : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    [Fintype V] [DecidableEq V] [CommRing A] {m a : ℕ}
    (endpoints : Fin m → Edge R C) (labelOrder : List (R ⊕ C)) (i : Fin a)

local notation "d" => packed endpoints labelOrder i
local notation "ids" => List.finRange m
local notation "slots" => records endpoints labelOrder a

section
variable (groups : V → Fin 64) (vertices : List V) (vn : vertices.Nodup) (va : ∀ v,v∈vertices)
variable (vertex : ∀ g, {e // label (packed endpoints labelOrder i).row
    (packed endpoints labelOrder i).col e=g} → {v // groups v=g})
    (vp : ∀ g v, List {e // vertex g e=v}) (tensor : V → List Bool → A)

local notation "S" => Ico (-(2:ℤ)^a) (2^a)
local notation "t(" j ")" => (2:ℤ)^i.val*(2*(j:ℤ)+1)

/-- Value on the constructor's actual packet inventory. Empty padded keys participate. -/
noncomputable def childValue (j : ℤ) (p w : ℕ) (hw : 0<w) (z invOdd : A)
    (pos : Fin (enum ((d).streamWeights p w) p).length) (g : Fin 64) : A :=
  SourceChild.assembledValue d groups ids List.mem_finRange vertices vn va slots
    (records_nd endpoints labelOrder a) (records_cover endpoints labelOrder i) vertex vp tensor
    S (a+1) p w t(j) z invOdd (((d).positions p w hw).symm pos).val g

/-- Mathematical contraction of the smaller network passed to the recursive call. -/
noncomputable def childContract (j : ℤ) (p w : ℕ) (hw : 0<w) (z invOdd : A)
    (pos : Fin (enum ((d).streamWeights p w) p).length) (g : Fin 64) : A :=
  ((d).paddedChild vertex (fun g v bits => tensor v.val ((vp g v).map bits)) S (a+1)
    p w t(j) z invOdd (((d).positions p w hw).symm pos).val g).contract

theorem childValue_eq_contract (j : ℤ) (p w : ℕ) (hw : 0<w) (z invOdd : A)
    (pos : Fin (enum ((d).streamWeights p w) p).length) (g : Fin 64) :
    childValue endpoints labelOrder i groups vertices vn va vertex vp tensor j p w hw z invOdd pos g =
    childContract endpoints labelOrder i groups vertex vp tensor j p w hw z invOdd pos g := by
  exact SourceChild.assembledValue_eq d groups ids (List.nodup_finRange _) List.mem_finRange vertices vn va
    slots (records_nd endpoints labelOrder a) (records_cover endpoints labelOrder i) vertex vp tensor
    S (a+1) p w t(j) z invOdd (((d).positions p w hw).symm pos).val g

noncomputable def parentValue (j : ℤ) (z invOdd : A) : A := by
  classical
  exact rawPoint (d).row (d).col (d).packet (d).slot
    (oldProduct (label (d).row (d).col) vertex (fun g v bits => tensor v.val ((vp g v).map bits)))
    S (a+1) t(j) z invOdd

theorem returned_point (j : ℤ) (p w : ℕ) (hw : 0<w) (bound : w≤a+1-i.val)
    (nilpotent : (2:A)^p=0) (z invOdd : A) :
    Layout.accumulate (childValue endpoints labelOrder i groups vertices vn va vertex vp tensor j p w hw z invOdd) =
    parentValue endpoints labelOrder i groups vertex vp tensor j z invOdd := by
  exact SourceChild.assembled_point d groups ids (List.nodup_finRange _) List.mem_finRange
    vertices vn va slots (records_nd endpoints labelOrder a) (records_cover endpoints labelOrder i)
    vertex vp tensor i.isLt (packed_within endpoints labelOrder i) j p w hw bound nilpotent z invOdd

include vn va in
/-- The sequential point loop needs only the recursive induction hypothesis on successful
child calls. Its result is the deformed parent. The counters include repeated requests. -/
theorem returned_success {ε : Type*} (j : ℤ) (p w : ℕ) (hw : 0<w) (bound : w≤a+1-i.val)
    (nilpotent : (2:A)^p=0) (z invOdd : A)
    (child : Fin (enum ((d).streamWeights p w) p).length → Fin 64 → Except ε A)
    (ih : ∀ b g v, child b g = .ok v → v =
      childContract endpoints labelOrder i groups vertex vp tensor j p w hw z invOdd b g)
    (out : SourcePointRun.Counters A)
    (success : SourcePointRun.runPoint (List.finRange _) (List.finRange 64) child = .ok out) :
    out.value = parentValue endpoints labelOrder i groups vertex vp tensor j z invOdd ∧
    out.calls = (enum ((d).streamWeights p w) p).length * 64 ∧
    out.adds = (enum ((d).streamWeights p w) p).length ∧ out.muls = out.calls := by
  obtain ⟨value,calls,adds,muls⟩ :=
    SourcePointRun.runPoint_success child
      (childValue endpoints labelOrder i groups vertices vn va vertex vp tensor j p w hw z invOdd)
      (fun b g v ok => (ih b g v ok).trans
        (childValue_eq_contract endpoints labelOrder i groups vertices vn va vertex vp tensor
          j p w hw z invOdd b g).symm) out success
  exact ⟨value.trans (returned_point endpoints labelOrder i groups vertices vn va vertex vp tensor
    j p w hw bound nilpotent z invOdd),calls,adds,muls.trans calls.symm⟩

end
end ModeCount.ReturnedSlotPoint
