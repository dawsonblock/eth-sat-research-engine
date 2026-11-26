import ModeCount.PacketSlots
import ModeCount.ReturnedPacking
import ModeCount.KeyCount
namespace ModeCount.PacketOrdinal
open Finset PythonPacketSlot CanonicalPacket WholeWord

abbrev Word (a : ℕ) := Fin a → Fin 64
def directed {a : ℕ} (c : Word a × Word a) : List Pair :=
  List.ofFn fun i => ((c.1 i).val,(c.2 i).val)

private theorem dir_inj {a : ℕ} : Function.Injective (@directed a) := by
  intro c d h
  have atPos (i : Fin a) := congrArg (fun ps : List Pair => ps[i.val]?) h
  apply Prod.ext
  · funext i
    apply Fin.ext
    have eq := atPos i
    simpa [directed,i.isLt] using congrArg (fun x : Option Pair => (x.getD (0,0)).1) eq
  · funext i
    apply Fin.ext
    have eq := atPos i
    simpa [directed,i.isLt] using congrArg (fun x : Option Pair => (x.getD (0,0)).2) eq

theorem bucket_size {m a : ℕ} (word : Fin m → Word a × Word a) (e : Fin m) :
    (bucket (directed ∘ word) (directed (word e))).length =
      (univ.filter fun v => word v=word e).card := by
  have eq (v : Fin m) : directed (word v)=directed (word e) ↔ word v=word e := dir_inj.eq_iff
  unfold bucket
  simp only [Function.comp_apply,eq]
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),List.toFinset_filter,List.toFinset_finRange]
  simp

variable {m a : ℕ} {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (edges : Fin m → Edge R C) (vs : List (R⊕C))
noncomputable def produced (e : Fin m) : Word a × Word a :=
  let s := vs.foldl (assign edges (words 64 a)) (fun _ => none)
  (read s (.inl (edges e).1),read s (.inr (edges e).2))
noncomputable def classHeight (a : ℕ) :=
  let word := produced (a:=a) edges vs
  let loads := fun c => (univ.filter fun e => word e=c).card
  ((univ.sup loads+2^a-1)/2^a)*2^a
private theorem height_dvd : 2^a∣classHeight edges vs a := dvd_mul_left _ _
private theorem in_height (e : Fin m) : let w := produced (a:=a) edges vs
    (bucket (directed ∘ w) (directed (w e))).length≤classHeight edges vs a := by
  dsimp only
  rw [bucket_size]
  let w := produced (a:=a) edges vs
  let loads := fun c => (univ.filter fun e => w e=c).card
  let x := univ.sup loads
  have h : loads (w e)≤x := Finset.le_sup (mem_univ _)
  have div := Nat.div_add_mod (x+2^a-1) (2^a)
  have rem := Nat.mod_lt (x+2^a-1) (by positivity : 0<2^a)
  rw [Nat.mul_comm (2^a)] at div
  change loads (w e)≤((x+2^a-1)/2^a)*2^a
  omega

private theorem dir_width (e : Fin m) : (directed (produced (a:=a) edges vs e)).length=a := by simp [directed]
private theorem dir_alphabet (e : Fin m) (v : Pair)
    (h : v∈directed (produced (a:=a) edges vs e)) : v.1<64 ∧ v.2<64 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact ⟨Fin.isLt _,Fin.isLt _⟩

/-- Concrete layout at one valuation, derived solely from the occurrence table,
vertex order and word width. All bucket and ordinal bounds are discharged. -/
noncomputable def packed (i : Fin a) := fromBuckets (directed ∘ produced edges vs)
  (dir_width edges vs) (dir_alphabet edges vs) (height_dvd edges vs) (in_height edges vs) i

theorem packed_labels (i : Fin a) (e : Fin m) : (packed edges vs i).row e=(produced edges vs e).1 i ∧
    (packed edges vs i).col e=(produced edges vs e).2 i := by
  have t := endpoint_labels (directed ∘ produced edges vs)
    (dir_width edges vs) (dir_alphabet edges vs) (height_dvd edges vs) (in_height edges vs) i e
  simpa [packed,directed,Function.comp_def] using t

theorem packed_within (i : Fin a) (e : Fin m) : (packed edges vs i).slot e<2^a :=
  slot_within _ _ _ _ _ _ e

/-- The sorted slot records returned in each padded packet, at its enumerated ID. -/
noncomputable def records (a : ℕ) (k : Fin (keys 64 a (classHeight edges vs a)).length) :=
  PacketSlots.contents (directed ∘ produced (a:=a) edges vs) ((keys 64 a (classHeight edges vs a)).get k)

theorem records_exact (i : Fin a) (k) (slot : ℕ) (e : Fin m) :
    (slot,e) ∈ records edges vs a k ↔
      (packed edges vs i).packet e=k ∧ (packed edges vs i).slot e=slot :=
  PacketSlots.slot_agreement _ (dir_width edges vs) (dir_alphabet edges vs)
    (height_dvd edges vs) (in_height edges vs) i k slot e

theorem records_cover (i : Fin a) (k) (e : Fin m) :
    (∃ slot, (slot,e) ∈ records edges vs a k) ↔ (packed edges vs i).packet e=k := by
  simp_rw [records_exact edges vs i]
  simp

theorem records_nd (a : ℕ) (k) : ((records edges vs a k).map Prod.snd).Nodup :=
  PacketSlots.wires_nodup _ _

noncomputable def returnedSlot (a : ℕ) (e : Fin m) :=
  PacketSlots.number (directed ∘ produced (a:=a) edges vs) e

theorem returnedSlot_eq (i : Fin a) (e : Fin m) :
    returnedSlot edges vs a e = (packed edges vs i).slot e := PacketSlots.number_eq _ _

theorem packed_injective (i : Fin a) : let d := packed edges vs i
    Function.Injective (fun e => (d.packet e,d.slot e)) := by
  dsimp only
  intro x y h
  have keyeq := congrArg ((keys 64 a (classHeight edges vs a)).get) (congrArg Prod.fst h)
  simp only [packed,fromBuckets,layout,lookup] at keyeq
  have patternEq := congrArg (fun z : Key => z.1) keyeq
  have blockEq := congrArg (fun z : Key => z.2) keyeq
  have slotEq := congrArg Prod.snd h
  apply real_wire_injection (directed ∘ produced (a:=a) edges vs)
  exact Prod.ext patternEq (Prod.ext blockEq slotEq)

theorem constructed_decrease {Δ : ℕ} (nd : vs.Nodup) (all : ∀ v,v∈vs)
    (rows : ∀ x,(univ.filter fun e => (edges e).1=x).card≤Δ)
    (cols : ∀ y,(univ.filter fun e => (edges e).2=y).card≤Δ)
    (large : 2*((64^a)^2)^2*Δ ≤ m) (room : 2^a*(64^a)^2 ≤ m) (active : 0 < m)
    (i : Fin a) (b : Fin 64) :
    let d := packed edges vs i
    let n := Fintype.card {e : Fin m ⊕ Fin m // RawLayout.label d.row d.col e=b}
    (keys 64 a (classHeight edges vs a)).length*2^a≤3*m ∧ 32*n≤3*m ∧ n < m := by
  have h := returned_children edges vs nd all rows cols large room active
  have r := funext fun e => (packed_labels edges vs i e).1
  have c := funext fun e => (packed_labels edges vs i e).2
  refine ⟨?_,?_⟩
  · rw [key_count]
    exact h.2.2.1
  · rw [r,c]
    exact h.2.2.2 i b

end ModeCount.PacketOrdinal
