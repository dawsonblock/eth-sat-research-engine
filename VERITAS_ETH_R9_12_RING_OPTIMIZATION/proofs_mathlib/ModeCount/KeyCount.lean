import ModeCount.PacketOrdinal
import ModeCount.PythonInventory
namespace ModeCount.PacketOrdinal
open Finset PythonPacketSlot
open scoped Classical

abbrev Pat := PythonInventory.Pattern
private def repr {r a : ℕ} (p : Pat r a) : List Pair :=
  List.ofFn fun i => ((p i).val.1.val,(p i).val.2.val)

private theorem aligned_count {r a : ℕ} (p : Pat r a) :
    CanonicalPacket.equalCount (repr p)=PythonInventory.equalCount p := by
  let same := fun i => decide ((p i).val.1=(p i).val.2)
  have nd := (List.nodup_finRange a).filter same
  have h := List.toFinset_card_of_nodup nd
  rw [List.toFinset_filter,List.toFinset_finRange] at h
  simp only [CanonicalPacket.equalCount,repr,List.ofFn_eq_map,List.countP_eq_length_filter,List.filter_map,List.length_map]
  simpa [PythonInventory.equalCount,same,Function.comp_def,Fin.ext_iff] using h.symm

private theorem pat_spec {r a : ℕ} (p : List Pair) (mem : p∈patterns r a) :
    p.length=a ∧ ∀ v∈p,v.1≤v.2 ∧ v.2<r := by
  induction a generalizing p with
  | zero => simp [patterns] at mem; subst p; simp
  | succ n ih =>
    obtain ⟨v,hv,tail⟩ := List.mem_flatMap.mp mem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp tail
    obtain ⟨lo,hlo,inner⟩ := List.mem_flatMap.mp hv
    obtain ⟨hi,hhi,rfl⟩ := List.mem_map.mp inner
    have hlt := List.mem_range.mp hlo
    obtain ⟨le,lt⟩ := List.mem_range'_1.mp hhi
    obtain ⟨len,valid⟩ := ih t ht
    refine ⟨by simp [len],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with eq|h
    · subst v; exact ⟨le,by change hi<r; omega⟩
    · exact valid v h

private theorem mem_repr {r a : ℕ} (p : Pat r a) : repr p∈patterns r a := by
  have h := mem_pattern r (repr p) (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨(p i).property,(p i).val.2.isLt⟩)
  simpa [repr] using h

private def readPat {r a : ℕ} (p : List Pair) (hp : p∈patterns r a) : Pat r a := fun i =>
  let j : Fin p.length := ⟨i.val,by rw [(pat_spec p hp).1]; exact i.isLt⟩
  let v := p.get j
  let h := (pat_spec p hp).2 v (List.get_mem ..)
  ⟨(⟨v.1,h.1.trans_lt h.2⟩,⟨v.2,h.2⟩),h.1⟩

private theorem repr_read {r a : ℕ} (p : List Pair) (h : p∈patterns r a) :
    repr (readPat p h)=p := by
  apply List.ext_getElem
  · simp [repr,(pat_spec p h).1]
  · intro i hx hy
    simp [repr,readPat]

private theorem repr_inj {r a : ℕ} : Function.Injective (@repr r a) := by
  intro p q eq
  funext i
  have h := congrArg (fun ps : List Pair => ps[i.val]?) eq
  simp [repr,i.isLt] at h
  apply Subtype.ext
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private def embedKey {r a H : ℕ} (k : Σ p : Pat r a, Fin (PythonInventory.blocks H p)) :
    {k : Key // k∈keys r a H} :=
  ⟨(repr k.1,k.2.val),List.mem_flatMap.mpr ⟨_,mem_repr k.1,List.mem_map.mpr
    ⟨_,List.mem_range.mpr (by simpa [CanonicalPacket.copies,aligned_count,PythonInventory.blocks] using k.2.isLt),rfl⟩⟩⟩

private theorem key_bij (r a H : ℕ) : Function.Bijective (@embedKey r a H) := by
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ eq
    have h := congrArg Subtype.val eq
    have pq := repr_inj (congrArg Prod.fst h)
    change p=q at pq
    subst q
    have ij : i=j := Fin.ext (congrArg Prod.snd h)
    subst j
    rfl
  · rintro ⟨k,mem⟩
    obtain ⟨ps,hps,hi⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    let p := readPat ps hps
    have rp : repr p=ps := repr_read _ _
    have jb : j<PythonInventory.blocks H p := by
      have h := List.mem_range.mp hj
      rwa [←rp,CanonicalPacket.copies,aligned_count] at h
    exact ⟨⟨p,⟨j,jb⟩⟩,Subtype.ext (Prod.ext rp rfl)⟩

theorem key_count (r a H : ℕ) : (keys r a H).length = ∑ p : Pat r a, PythonInventory.blocks H p := by
  let e := (List.Nodup.getEquiv _ (keys_nodup r a H)).trans (Equiv.ofBijective _ (key_bij r a H)).symm
  simpa [Fintype.card_sigma] using Fintype.card_congr e

end ModeCount.PacketOrdinal
