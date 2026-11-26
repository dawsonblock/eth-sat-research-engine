import ModeCount.ReturnedSlotPoint
import ModeCount.NetworkEdges

namespace ModeCount.ReturnedNetwork
open RawLayout PacketOrdinal PythonOdometer WholeWord

variable {R C : Type*} {m : ℕ}

def rowWrites (vs : List (R ⊕ C)) (ps : R ⊕ C → List (Fin m)) :=
  NetworkEdges.writes (vs.filterMap Sum.getLeft?) (fun r => ps (.inl r))

def colWrites (vs : List (R ⊕ C)) (ps : R ⊕ C → List (Fin m)) :=
  NetworkEdges.writes (vs.filterMap Sum.getRight?) (fun c => ps (.inr c))

/-- Finite types name the declared source vertices on each side. A Fin wire
encodes the successful range check; the owner premises are the checks on the
two tagged dictionaries. The original vertex and port tuple orders are data. -/
structure Parent (R C : Type*) (m : ℕ) where
  vertices : List (R ⊕ C)
  identity : R ⊕ C → ℕ
  ports : R ⊕ C → List (Fin m)
  unique : vertices.Nodup
  all : ∀ v,v∈vertices
  rows : ((rowWrites vertices ports).map Prod.fst).Nodup
  cols : ((colWrites vertices ports).map Prod.fst).Nodup
  total : (rowWrites vertices ports).length + (colWrites vertices ports).length = 2*m

namespace Parent
variable (N : Parent R C m)
def ends := NetworkEdges.endpoints _ _ N.rows N.cols N.total

def owner : Fin m ⊕ Fin m → R ⊕ C :=
  Sum.elim (fun e => .inl (N.ends e).1) (fun e => .inr (N.ends e).2)

def sideWire (v : R ⊕ C) (e : Fin m) : Fin m ⊕ Fin m := v.elim (fun _ => .inl e) (fun _ => .inr e)

theorem port_owner (v : R ⊕ C) (e : Fin m) (h : e ∈ N.ports v) :
    N.owner (sideWire v e) = v := by
  cases v with
  | inl r =>
    have mem : (e,r) ∈ rowWrites N.vertices N.ports := (NetworkEdges.write_iff _ _ _ _).mpr
      ⟨List.mem_filterMap.mpr ⟨.inl r,N.all _,rfl⟩,h⟩
    change Sum.inl (N.ends e).1 = _
    simp [ends, NetworkEdges.endpoints, NetworkEdges.read_owner _ _ _ N.rows mem]
  | inr c =>
    have mem : (e,c) ∈ colWrites N.vertices N.ports := (NetworkEdges.write_iff _ _ _ _).mpr
      ⟨List.mem_filterMap.mpr ⟨.inr c,N.all _,rfl⟩,h⟩
    change Sum.inr (N.ends e).2 = _
    simp [ends, NetworkEdges.endpoints, NetworkEdges.read_owner _ _ _ N.cols mem]

/-- Python sorts by (side,identity), so column precedes row. The child constructor
still traverses the original vertex tuple. -/
def labelOrder := N.vertices.mergeSort fun x y =>
  let side (v : R ⊕ C) : ℕ := v.elim (fun _ => 1) (fun _ => 0)
  decide (side x < side y ∨ (side x=side y ∧ N.identity x ≤ N.identity y))

variable [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {a : ℕ} (i : Fin a)
noncomputable def group (v : R ⊕ C) : Fin 64 :=
  WholeWord.read (N.labelOrder.foldl (assign N.ends (words 64 a)) (fun _ => none)) v i

local notation "d" => packed N.ends N.labelOrder i

theorem owner_group (e : Fin m ⊕ Fin m) : N.group i (N.owner e) = label (d).row (d).col e := by
  cases e with
  | inl e => exact (packed_labels N.ends N.labelOrder i e).1.symm
  | inr e => exact (packed_labels N.ends N.labelOrder i e).2.symm

noncomputable def vertex (g : Fin 64) (e : {e // label (d).row (d).col e=g}) :
    {v // N.group i v=g} := ⟨N.owner e.val,(N.owner_group i e.val).trans e.property⟩

/-- Read each retained parent tensor in exactly its own supplied port order. -/
noncomputable def inherited (g : Fin 64) (v : {v // N.group i v=g}) :
    List {e // N.vertex i g e=v} :=
  (N.ports v.val).attach.map fun e =>
    let tag := sideWire v.val e.val
    have own : N.owner tag=v.val := N.port_owner v.val e.val e.property
    let kept : {h // label (d).row (d).col h=g} :=
      ⟨tag,(N.owner_group i tag).symm.trans ((congrArg (N.group i) own).trans v.property)⟩
    ⟨kept,Subtype.ext own⟩

theorem inherited_order (g : Fin 64) (v : {v // N.group i v=g}) :
    ((N.inherited i g v).map (fun e => e.val.val)) = (N.ports v.val).map (sideWire v.val) := by
  simp [inherited, List.map_map, Function.comp_def]

/-- Successful local recursion on the source parent. The only numerical premise
on recursive callbacks is correctness for the constructed smaller network. -/
theorem point_on_parent {A ε : Type*} [CommRing A] (tensor : R ⊕ C → List Bool → A)
    (j : ℤ) (p w : ℕ) (hw : 0<w) (bound : w≤a+1-i.val) (nilpotent : (2:A)^p=0)
    (z invOdd : A) (child : Fin (enum ((d).streamWeights p w) p).length → Fin 64 → Except ε A)
    (ih : ∀ b g v, child b g = .ok v → v =
      ReturnedSlotPoint.childContract N.ends N.labelOrder i (N.group i) (N.vertex i)
        (N.inherited i) tensor j p w hw z invOdd b g)
    (out : SourcePointRun.Counters A) (ok : SourcePointRun.runPoint (List.finRange _)
      (List.finRange 64) child = .ok out) :
    out.value = ReturnedSlotPoint.parentValue N.ends N.labelOrder i (N.group i) (N.vertex i)
      (N.inherited i) tensor j z invOdd ∧ out.calls=(enum ((d).streamWeights p w) p).length*64 ∧
      out.adds=(enum ((d).streamWeights p w) p).length ∧ out.muls=out.calls :=
  ReturnedSlotPoint.returned_success N.ends N.labelOrder i (N.group i) N.vertices N.unique N.all
    (N.vertex i) (N.inherited i) tensor j p w hw bound nilpotent z invOdd child ih out ok

end Parent
end ModeCount.ReturnedNetwork
