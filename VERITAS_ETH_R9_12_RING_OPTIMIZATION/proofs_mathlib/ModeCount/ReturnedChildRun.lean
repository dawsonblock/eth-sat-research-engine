import ModeCount.ReturnedNetwork
import ModeCount.ConcreteRecursion

namespace ModeCount.ReturnedChildRun
open Creation Packet RawLayout Hermite PacketOrdinal PythonOdometer
open scoped Polynomial

noncomputable section
variable {F : twoIntegral[X]} {ell : ℕ} (hf : F.Monic)
    (plan : (U : Input F ell) → Option (Active U))
    {E V P E' V' : Type} [Fintype E] [Fintype V] [Fintype P] [Fintype E'] [Fintype V']
    (wire : E' ≃ E) (vertex : V' ≃ V) (depth p : ℕ) (row : E → V) (pkt : E → P)
    (old : ∀ v, ({e // row e=v} → Bool) → RingUV F ell)
    (recipe : ∀ k, ({e // pkt e=k} → Bool) → Working F ell p)

/-- The inherited entry remains integral; only a newly constructed packet is frozen
at creation precision. A child's call uses the dense source wire and row IDs. -/
def invoke : Working F ell p :=
  let frozen := ChildNetwork.mk row pkt old (fun k bits => packetLift hf ell p (recipe k bits))
  run hf plan (childInput depth p (SourceChild.reindex frozen wire vertex))

theorem invoke_spec [DecidableEq E] :
    invoke hf plan wire vertex depth p row pkt old recipe =
    (ChildNetwork.mk row pkt (fun v bits => reduceUV (reduceScalar p) F ell (old v bits)) recipe).contract := by
  classical
  let H := ChildNetwork.mk row pkt old (fun k bits => packetLift hf ell p (recipe k bits))
  unfold invoke
  rw [run_correct]
  change reduceUV (reduceScalar p) F ell (SourceChild.reindex H wire vertex).contract = _
  rw [SourceChild.reindex_contract,← contract_map]
  have read : (fun k bits => reduceUV (reduceScalar p) F ell (packetLift hf ell p (recipe k bits))) = recipe := by
    funext k bits; exact packetLift_section hf ell p _
  exact congrArg (fun entries => (ChildNetwork.mk row pkt
    (fun v bits => reduceUV (reduceScalar p) F ell (old v bits)) entries).contract) read

end

noncomputable section
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {m a : ℕ}
    (N : ReturnedNetwork.Parent R C m) (i : Fin a)
    {F : twoIntegral[X]} {ell : ℕ} (hf : F.Monic)
    (plan : (U : Input F ell) → Option (Active U))
    (tensor : R ⊕ C → List Bool → RingUV F ell)
    (depth : ℕ) (j : ℤ) (p w : ℕ) (hw : 0<w) (z invOdd : Working F ell p)

local notation "d" => packed N.ends N.labelOrder i
local notation "grp" => label (DirectedLayout.Layout.row d) (DirectedLayout.Layout.col d)
local notation "modes" => List.length (enum (DirectedLayout.Layout.streamWeights d p w) p)
local notation "red" => reduceUV (reduceScalar p) F ell

def callback (pos : Fin modes) (g : Fin 64) : Working F ell p :=
  let old := fun (v : {v // N.group i v=g}) (bits : {e // N.vertex i g e=v} → Bool) =>
    tensor v.val ((N.inherited i g v).map bits)
  let K := (d).paddedChild (N.vertex i) (fun group v bits =>
    red (tensor v.val ((N.inherited i group v).map bits)))
    (Finset.Ico (-(2:ℤ)^a) (2^a)) (a+1) p w ((2:ℤ)^i.val*(2*j+1)) z invOdd
    (((d).positions p w hw).symm pos).val g
  invoke hf plan (SourceChild.wireOrder (List.finRange m) (List.nodup_finRange _) List.mem_finRange grp g)
    (SourceChild.vertexOrder N.vertices N.unique N.all (N.group i) g)
    (depth+1) p (N.vertex i g) (fun e => halfPacket (d).packet e.val) old K.packetEntry

theorem callback_correct (pos : Fin modes) (g : Fin 64) :
    callback N i hf plan tensor depth j p w hw z invOdd pos g =
    ReturnedSlotPoint.childContract N.ends N.labelOrder i (N.group i) (N.vertex i) (N.inherited i)
      (fun v bits => red (tensor v bits)) j p w hw z invOdd pos g := by
  unfold callback
  dsimp only
  exact invoke_spec ..

/-- The calls in this point loop run the well-founded solver on the actual
reindexed, frozen child inputs. There is no child-value hypothesis. -/
theorem recursive_point {ε : Type} (bound : w≤a+1-i.val) (nilpotent : (2:Working F ell p)^p=0)
    (out : SourcePointRun.Counters (Working F ell p))
    (success : SourcePointRun.runPoint (List.finRange modes) (List.finRange 64)
      (fun b g => (Except.ok (ε:=ε) (callback N i hf plan tensor depth j p w hw z invOdd b g))) = .ok out) :
    out.value = ReturnedSlotPoint.parentValue N.ends N.labelOrder i (N.group i) (N.vertex i)
      (N.inherited i) (fun v bits => red (tensor v bits)) j z invOdd ∧
      out.calls=modes*64 ∧ out.adds=modes ∧ out.muls=out.calls := by
  apply N.point_on_parent i _ j p w hw bound nilpotent z invOdd _ _ out success
  intro b g v ok
  cases ok
  exact callback_correct N i hf plan tensor depth j p w hw z invOdd b g

/-- With total mathematical callbacks, the point computation completes with
the stated value and exact loop counts. No successful-run premise is required. -/
theorem complete_point (bound : w≤a+1-i.val) (nilpotent : (2:Working F ell p)^p=0) :
    SourcePointRun.runPoint (List.finRange modes) (List.finRange 64)
      (fun b g => (Except.ok (ε:=Empty) (callback N i hf plan tensor depth j p w hw z invOdd b g))) =
      .ok ⟨ReturnedSlotPoint.parentValue N.ends N.labelOrder i (N.group i) (N.vertex i)
        (N.inherited i) (fun v bits => red (tensor v bits)) j z invOdd,modes*64,modes,modes*64⟩ := by
  cases h : SourcePointRun.runPoint (List.finRange modes) (List.finRange 64)
      (fun b g => (Except.ok (ε:=Empty) (callback N i hf plan tensor depth j p w hw z invOdd b g))) with
  | error impossible => exact impossible.elim
  | ok out =>
    obtain ⟨value,calls,adds,muls⟩ := recursive_point N i hf plan tensor depth j p w hw z invOdd
      bound nilpotent out h
    cases out
    simp_all

end
end ModeCount.ReturnedChildRun
