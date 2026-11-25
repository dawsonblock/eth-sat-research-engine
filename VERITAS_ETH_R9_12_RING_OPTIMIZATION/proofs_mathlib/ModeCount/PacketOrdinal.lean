import ModeCount.OccurrencePacking
import ModeCount.DirectedLayout
namespace ModeCount.PacketOrdinal
open CanonicalPacket PythonPacketSlot
open scoped Classical

abbrev Key := List Pair × ℕ

/-- The three nested streams in packet_keys, in Python product order. -/
def pairs (r : ℕ) : List Pair :=
  (List.range r).flatMap fun lo => (List.range' lo (r-lo)).map fun hi => (lo,hi)
def patterns (r : ℕ) : ℕ → List (List Pair)
  | 0 => [[]]
  | a+1 => (pairs r).flatMap fun v => (patterns r a).map (v :: ·)
def keys (r a H : ℕ) : List Key := (patterns r a).flatMap fun p =>
  (List.range (H/copies p)).map fun k => (p,k)

private theorem nd_blocks {α β γ : Type*} (ls : List α) (ts : α → List β)
    (mk : α → β → γ) (tag : γ → α) (read : ∀ x y,tag (mk x y)=x)
    (unique : ∀ x, Function.Injective (mk x)) (nd : ls.Nodup) (inner : ∀ x,(ts x).Nodup) :
    (ls.flatMap fun x => (ts x).map (mk x)).Nodup :=
  List.nodup_flatMap.mpr ⟨fun x _ => (inner x).map (unique x),
    nd.imp fun {x y} ne item hx hy => by
      obtain ⟨a,_,e₁⟩ := List.mem_map.mp hx
      obtain ⟨b,_,e₂⟩ := List.mem_map.mp hy
      exact ne ((read x a).symm.trans ((congrArg tag (e₁.trans e₂.symm)).trans (read y b)))⟩

private theorem pairs_nodup (r : ℕ) : (pairs r).Nodup :=
  nd_blocks _ _ Prod.mk Prod.fst (fun _ _ => rfl) (fun _ _ _ h => congrArg Prod.snd h)
    List.nodup_range (fun _ => List.nodup_range' 1)

private theorem patterns_nodup (r a : ℕ) : (patterns r a).Nodup := by
  induction a with
  | zero => simp [patterns]
  | succ a ih =>
    exact nd_blocks _ _ List.cons (fun vs => vs.headD (0,0)) (fun _ _ => rfl)
      (fun _ _ _ h => (List.cons.inj h).2) (pairs_nodup r) (fun _ => ih)

theorem keys_nodup (r a H : ℕ) : (keys r a H).Nodup :=
  nd_blocks _ _ Prod.mk Prod.fst (fun _ _ => rfl) (fun _ _ _ h => congrArg Prod.snd h)
    (patterns_nodup r a) (fun _ => List.nodup_range)

private theorem mem_pair {r : ℕ} (v : Pair) (sorted : v.1≤v.2) (bound : v.2<r) : v∈pairs r := by
  rcases v with ⟨x,y⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_range.mpr (lt_of_le_of_lt sorted bound),List.mem_map.mpr ⟨y,?_,rfl⟩⟩
  exact List.mem_range'_1.mpr ⟨sorted,by change y< x+(r-x); omega⟩

theorem mem_pattern (r : ℕ) (ps : List Pair)
    (valid : ∀ v∈ps,v.1≤v.2 ∧ v.2<r) : ps∈patterns r ps.length := by
  induction ps with
  | nil => simp [patterns]
  | cons v ps ih =>
    have hv := valid v (by simp)
    exact List.mem_flatMap.mpr ⟨v,mem_pair v hv.1 hv.2,
      List.mem_map.mpr ⟨ps,ih (fun v h => valid v (by simp [h])),rfl⟩⟩

def keyOf (xs : List Pair) (n : ℕ) : Key := (pattern xs,n/copies xs)
def slotOf (xs : List Pair) (n : ℕ) := (encodeAddress xs n).2.2

theorem mem_key {r a H n : ℕ} (xs : List Pair) (width : xs.length=a)
    (bound : ∀ v∈xs,v.1<r ∧ v.2<r) (aligned : 2^a∣H) (height : n<H) :
    keyOf xs n∈keys r a H := by
  subst a
  have hp := mem_pattern r (pattern xs) (by
    intro v h
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨min_le_max,max_lt (bound u mem).1 (bound u mem).2⟩)
  simp only [pattern,List.length_map] at hp
  have range := (key_in_range xs aligned height).1
  apply List.mem_flatMap.mpr
  exact ⟨pattern xs,hp,List.mem_map.mpr ⟨_,List.mem_range.mpr range,rfl⟩⟩

/-- The ordinal used by child packet lookup indexes the enumerated key. -/
def ordinal (ks : List Key) (k : Key) (h : k∈ks) : Fin ks.length :=
  ⟨ks.idxOf k,List.idxOf_lt_length_iff.mpr h⟩

theorem lookup (ks : List Key) (k : Key) (h : k∈ks) : ks.get (ordinal ks k h)=k := by
  apply List.idxOf_get

def layout {m r a H : ℕ} [NeZero r] (xs : Fin m → List Pair) (off : Fin m → ℕ)
    (mem : ∀ e,keyOf (xs e) (off e)∈keys r a H) (i : Fin a) :
    DirectedLayout.Layout (Fin m) (Fin (keys r a H).length) (Fin r) where
  packet e := ordinal _ _ (mem e)
  slot e := slotOf (xs e) (off e)
  pair k b := Fin.ofNat r (symbol (((keys r a H).get k).1[i.val]?.getD (0,0)) b)
  i := i.val

/-- Both sides read the actual endpoint symbols at this coordinate through
the ordinal lookup, including the copy bits of equal-label coordinates. -/
theorem layout_labels {m r a H : ℕ} [NeZero r] (xs : Fin m → List Pair) (off : Fin m → ℕ)
    (mem : ∀ e,keyOf (xs e) (off e)∈keys r a H) (width : ∀ e,(xs e).length=a)
    (i : Fin a) (e : Fin m) :
    let d := layout xs off mem i
    let v := (xs e).get ⟨i.val,by rw [width]; exact i.isLt⟩
    d.row e=Fin.ofNat r v.1 ∧ d.col e=Fin.ofNat r v.2 := by
  let j : Fin (xs e).length := ⟨i.val,by rw [width]; exact i.isLt⟩
  have lab := labels (xs e) (off e%copies (xs e)) 0 0 0 (by decide) j
  have pget : ((pattern (xs e))[i.val]?).getD (0,0)=sorted ((xs e).get j) := by
    simp [pattern,List.getElem?_eq_getElem (by exact j.isLt : i.val < (xs e).length),j]
  have clean (v : Pair) (b : Bool) : symbol (sorted v) b=symbol v b := by
    cases b <;> simp [symbol,sorted,min_eq_left min_le_max,max_eq_right min_le_max]
  have orientation (n : ℕ) : (layout xs off mem i).orientation n=n.testBit i.val := by
    apply Bool.eq_iff_iff.mpr
    simp [DirectedLayout.Layout.orientation,layout,Nat.testBit_eq_decide_div_mod_eq]
    exact @decide_eq_true_iff _ _
  dsimp only
  unfold DirectedLayout.Layout.row DirectedLayout.Layout.col
  rw [orientation]
  simp only [layout,lookup,keyOf,pget,clean,slotOf,encodeAddress]
  simp only [Nat.zero_add,j] at lab
  exact ⟨congrArg (Fin.ofNat r) lab.1,congrArg (Fin.ofNat r) lab.2⟩

end ModeCount.PacketOrdinal
