import ModeCount.PackedPoint
import Mathlib.Data.List.Dedup

namespace ModeCount.PacketSlots
open PacketOrdinal PythonPacketSlot CanonicalPacket

variable {m : ℕ} (xs : Fin m → List Pair)

/-- First occurrence order of directed classes, as in the insertion-ordered buckets. -/
def classes := (((List.finRange m).map xs).reverse.dedup).reverse

def entries (c : List Pair) : List (Key × (ℕ × Fin m)) :=
  (bucket xs c).zipIdx.map fun (e, n) => (keyOf c n, slotOf c n, e)

def tagged := (classes xs).flatMap (entries xs)

def pairLE (x y : ℕ × Fin m) : Bool :=
  decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val ≤ y.2.val))

/-- Project the sorted (slot, wire) list of occupied[key], defaulting to empty. -/
def contents (key : Key) : List (ℕ × Fin m) :=
  (((tagged xs).filter fun entry => entry.1 == key).map Prod.snd).mergeSort pairLE

/-- packet_keys supplies the outer tuple position, including unoccupied keys. -/
def packets (ks : List Key) : List (Key × List (ℕ × Fin m)) := ks.map fun k => (k,contents xs k)

theorem packet_at (ks : List Key) (k : Fin ks.length) :
    (packets xs ks)[k.val]'(by simp [packets,k.isLt]) = (ks.get k,contents xs (ks.get k)) := by
  simp [packets]

private theorem mem_class (e : Fin m) : xs e ∈ classes xs := by
  simp [classes,List.mem_map.mpr ⟨e,List.mem_finRange e,rfl⟩]

private theorem bucket_nd (c : List Pair) : (bucket xs c).Nodup :=
  (List.nodup_finRange m).filter _

private theorem class_index (c : List Pair) (e : Fin m) (n : ℕ) :
    (e,n) ∈ (bucket xs c).zipIdx ↔ xs e = c ∧ offset xs e = n := by
  rw [List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.mp h
    have mem : e ∈ bucket xs c := he ▸ List.getElem_mem hn
    have ce : xs e=c := (List.mem_filter.mp mem).2 |> of_decide_eq_true
    refine ⟨ce,?_⟩
    unfold offset
    rw [ce,←he]
    exact (bucket_nd xs c).idxOf_getElem n hn
  · rintro ⟨rfl,rfl⟩
    have ok := offset_in_class xs e
    exact List.getElem?_eq_some_iff.mpr ⟨ok,List.idxOf_get ok⟩

theorem tagged_entry (key : Key) (sl : ℕ) (e : Fin m) :
    (key,sl,e) ∈ tagged xs ↔
      keyOf (xs e) (offset xs e) = key ∧ slotOf (xs e) (offset xs e) = sl := by
  constructor
  · intro mem
    obtain ⟨c,_,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨f,n⟩,hn,eq⟩ := List.mem_map.mp h
    change (keyOf c n,slotOf c n,f) = (key,sl,e) at eq
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    obtain ⟨rfl,rfl⟩ := (class_index xs _ _ _).mp hn
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact List.mem_flatMap.mpr ⟨xs e,mem_class xs e,List.mem_map.mpr
      ⟨(e,offset xs e),(class_index xs _ _ _).mpr ⟨rfl,rfl⟩,rfl⟩⟩

theorem contents_entry (key : Key) (sl : ℕ) (e : Fin m) :
    (sl,e) ∈ contents xs key ↔
      keyOf (xs e) (offset xs e) = key ∧ slotOf (xs e) (offset xs e) = sl := by
  rw [←tagged_entry,contents,List.mem_mergeSort]
  constructor
  · intro h
    obtain ⟨⟨k,v⟩,hkv,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hkv
    simpa using (show k=key from beq_iff_eq.mp eq) ▸ mem
  · intro h
    exact List.mem_map.mpr ⟨(key,sl,e),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

private theorem wire_list : (tagged xs).map (fun x => x.2.2) =
    (classes xs).flatMap (bucket xs) := by
  simp [tagged,entries,List.map_flatMap,List.map_map,Function.comp_def,List.zipIdx_map_fst]

theorem wires_nodup (key : Key) : ((contents xs key).map Prod.snd).Nodup := by
  have all : ((tagged xs).map (fun x => x.2.2)).Nodup := by
    rw [wire_list,List.nodup_flatMap]
    refine ⟨fun c _ => bucket_nd xs c,?_⟩
    have unique : (classes xs).Nodup := by simp [classes,List.nodup_dedup]
    apply unique.imp
    intro c d cd e hc hd
    exact cd ((of_decide_eq_true (List.mem_filter.mp hc).2).symm.trans
      (of_decide_eq_true (List.mem_filter.mp hd).2))
  unfold contents
  apply ((List.mergeSort_perm _ _).map Prod.snd).nodup_iff.mpr
  rw [List.map_map]
  exact ((List.filter_sublist (l:=tagged xs)).map _).nodup all

theorem sorted_slots (key : Key) : (contents xs key).Pairwise (fun x y => pairLE x y = true) := by
  apply List.pairwise_mergeSort
  · intro a b c; simp only [pairLE,decide_eq_true_eq]; omega
  · intro a b; simp only [pairLE,Bool.or_eq_true,decide_eq_true_eq]; omega

def readSlot (key : Key) (e : Fin m) : Option ℕ :=
  ((contents xs key).find? (fun se => se.2 == e)).map Prod.fst

theorem read_slot (e : Fin m) :
    readSlot xs (keyOf (xs e) (offset xs e)) e = some (slotOf (xs e) (offset xs e)) := by
  let key := keyOf (xs e) (offset xs e)
  let sl := slotOf (xs e) (offset xs e)
  have member : (sl,e) ∈ contents xs key := (contents_entry xs _ _ _).mpr ⟨rfl,rfl⟩
  change ((contents xs key).find? (fun se => se.2 == e)).map Prod.fst = some sl
  cases h : (contents xs key).find? (fun se => se.2 == e) with
  | none => exact False.elim ((List.find?_eq_none.mp h) _ member (by simp))
  | some se =>
    have eq : se.2=e := beq_iff_eq.mp (List.find?_some (p := fun pair : ℕ × Fin m => pair.2 == e) h)
    obtain ⟨v,f⟩ := se
    change f=e at eq
    subst f
    have val := ((contents_entry xs _ _ _).mp (List.mem_of_find?_eq_some h)).2
    exact congrArg some val.symm

/-- Numeric slot carried by the stored tuple. A real wire always has a record. -/
def number (e : Fin m) : ℕ :=
  (readSlot xs (keyOf (xs e) (offset xs e)) e).get (by rw [read_slot]; rfl)

theorem number_eq (e : Fin m) : number xs e = slotOf (xs e) (offset xs e) := by
  simp [number,read_slot]

section
variable {r a H : ℕ} [NeZero r] (width : ∀ e,(xs e).length=a)
    (alphabet : ∀ e v,v∈xs e → v.1<r ∧ v.2<r) (aligned : 2^a∣H)
    (bounds : ∀ e,(bucket xs (xs e)).length≤H) (i : Fin a)
local notation "d" => fromBuckets xs width alphabet aligned bounds i

theorem slot_agreement (k : Fin (keys r a H).length) (sl : ℕ) (e : Fin m) :
    (sl,e) ∈ contents xs ((keys r a H).get k) ↔ (d).packet e=k ∧ (d).slot e=sl := by
  rw [contents_entry]
  have read : (keys r a H).get ((d).packet e) = keyOf (xs e) (offset xs e) := lookup _ _ (mem_key _ (width e) (alphabet e) aligned ((offset_in_class xs e).trans_le (bounds e)))
  rw [←read]
  exact and_congr (keys_nodup r a H).get_inj_iff Iff.rfl

theorem wire_cover (k : Fin (keys r a H).length) (e : Fin m) :
    (∃ sl, (sl,e) ∈ contents xs ((keys r a H).get k)) ↔ (d).packet e=k := by
  simp_rw [slot_agreement xs width alphabet aligned bounds i]
  simp

theorem cauchy_difference (k : Fin (keys r a H).length) {row col : Fin m} {x y : ℕ}
    (hr : (x,row) ∈ contents xs ((keys r a H).get k))
    (hc : (y,col) ∈ contents xs ((keys r a H).get k)) :
    (y:ℤ)-x = ((d).slot col:ℤ)-(d).slot row := by
  rw [((slot_agreement xs width alphabet aligned bounds i _ _ _).mp hr).2,
      ((slot_agreement xs width alphabet aligned bounds i _ _ _).mp hc).2]

end
end ModeCount.PacketSlots
