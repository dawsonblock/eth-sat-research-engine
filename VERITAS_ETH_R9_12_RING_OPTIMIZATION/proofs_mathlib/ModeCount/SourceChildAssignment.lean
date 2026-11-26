import ModeCount.SourceChildIncidence

namespace ModeCount.SourceChild

variable {E G : Type*} [DecidableEq E] [DecidableEq G]

def denseRead {n : ℕ} (bits : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i<n then bits ⟨i,h⟩ else false

def extendBits (ids : List (E ⊕ E)) (b : Fin ids.length → Bool) (e : E ⊕ E) :=
  denseRead b (ids.idxOf e)

theorem read_dense (ids : List (E ⊕ E)) (nd : ids.Nodup) (b : Fin ids.length → Bool) :
    readBit ids (extendBits ids b) = denseRead b := by
  funext i
  by_cases h : i<ids.length
  · simp [readBit,extendBits, List.getElem?_eq_getElem h, nd.idxOf_getElem i h]
  · simp [readBit,denseRead,h,List.getElem?_eq_none (Nat.le_of_not_gt h)]

def decodeTuple {n : ℕ} {T : Type*} (order : Fin n ≃ T) (bits : List Bool) (port : T) : Bool :=
  bits[(order.symm port).val]?.getD false

theorem decode_ofFn {n : ℕ} {T : Type*} (order : Fin n ≃ T) (v : T → Bool) :
    decodeTuple order (List.ofFn (fun i => v (order i))) = v := by
  funext port
  have h : (order.symm port).val < (List.ofFn (fun i => v (order i))).length := by simp
  simp [decodeTuple,List.getElem?_eq_getElem h]

theorem decode_packet (edges : List E) (ea : ∀ e, e ∈ edges)
    (groups : E ⊕ E → G) (g : G) (slots : List (ℕ × E))
    (nd : (slots.map Prod.snd).Nodup) (pkt : E → P) (k : P)
    (layout : ∀ e, (∃ slot, (slot,e) ∈ slots) ↔ pkt e=k) (value : E ⊕ E → Bool) :
    let ids := retained edges groups g
    let order := packetOrder edges ea groups g slots nd pkt k layout
    decodeTuple order ((packetPorts ids slots).map (readBit ids value)) = fun e => value e.val.val := by
  dsimp only
  rw [packetOrder_read edges ea groups g slots nd pkt k layout value]
  exact decode_ofFn _ (fun e : {e : {x // groups x=g} // Sum.elim pkt pkt e.val=k} => value e.val.val)

end ModeCount.SourceChild
