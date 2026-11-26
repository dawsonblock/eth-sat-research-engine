import ModeCount.TannerWalsh
import ModeCount.PacketAddress

namespace ModeCount.TannerChecks
open Finset TannerWalsh
open scoped Classical
noncomputable section

abbrev Ports (d : ℕ) := Finset (Fin d)
abbrev Edge (l d : ℕ) := Word l × Fin d
variable {l c d m : ℕ}

def validLocal (d L : ℕ) (rows : Fin c → Ports d) :=
  ∀ v : Ports d, v.Nonempty → v.card ≤ (d-1)/L → ∃ r, ¬Even (v∩rows r).card

theorem local_load {L : ℕ} (pos : 0<L) (hd : 0<d) (rows : Fin c → Ports d)
    (passed : validLocal d L rows) (v : Ports d) (nz : v.Nonempty)
    (checks : ∀ r, Even (v∩rows r).card) : d ≤ L*v.card := by
  by_contra! small
  have light : v.card ≤ (d-1)/L := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [Nat.mul_comm]; omega)
  obtain ⟨r,reject⟩ := passed v nz light
  exact reject (checks r)

def localRows (bits : ℕ) (c d : ℕ) (r : Fin c) : Ports d :=
  univ.filter fun j => bits.testBit (r.val*d+j.val)

def shifts (bits : ℕ) (l d : ℕ) (j : Fin d) : Word l := fun i => bits.testBit (j.val*l+i.val)

def findLocal (c d L : ℕ) : Option (Fin c → Ports d) :=
  ((List.range (2^(c*d))).find? (fun b => decide (validLocal d L (localRows b c d)))).map
    (fun b => localRows b c d)

def findShifts (l d L : ℕ) : Option (Fin d → Word l) :=
  ((List.range (2^(d*l))).find? (fun b => decide (Biased (shifts b l d) L))).map
    (fun b => shifts b l d)

theorem local_search_sound {L : ℕ} {rows : Fin c → Ports d} (hit : findLocal c d L = some rows) :
    validLocal d L rows := by
  simp [findLocal] at hit
  obtain ⟨b,⟨accepted,_,_⟩,rfl⟩ := hit
  exact accepted

theorem shift_search_sound {L : ℕ} {s : Fin d → Word l} (hit : findShifts l d L=some s) :
    Biased s L := by
  simp [findShifts] at hit
  obtain ⟨b,⟨accepted,_,_⟩,rfl⟩ := hit
  exact accepted

/-- The integer address is u*d+j. The index u uses low bits first. -/
def address (l d : ℕ) : Edge l d ≃ Fin (2^l*d) :=
  (((PacketAddress.bits l).symm.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv)

def retained (l d m : ℕ) (room : m≤2^l*d) : Fin m ↪ Edge l d :=
  (Fin.castLEEmb room).trans (address l d).symm.toEmbedding

theorem address_value (x : Fin (2^l)) (j : Fin d) :
    (address l d (PacketAddress.bits l x,j)).val=x.val*d+j.val := by
  simp [address,finProdFinEquiv, Nat.mul_comm,Nat.add_comm]

def row (e : Edge l d) := e.1
def col (s : Fin d → Word l) (e : Edge l d) := xor e.1 (s e.2)

def port (s : Fin d → Word l) (right : Bool) (u : Word l) : Fin d ↪ Edge l d where
  toFun j := (if right then xor u (s j) else u,j)
  inj' _ _ eq := congrArg Prod.snd eq

def endpoint (s : Fin d → Word l) (right : Bool) (e : Edge l d) :=
  if right then col s e else row e

private theorem at_vertex (s : Fin d → Word l) (right : Bool) (u : Word l) (e : Edge l d) :
    port s right u e.2=e ↔ endpoint s right e=u := by
  obtain ⟨x,j⟩ := e
  cases right
  · simp [port,endpoint,row,eq_comm]
  · simp only [port,endpoint,col,if_true,Function.Embedding.coeFn_mk,Prod.mk.injEq,and_true]
    constructor <;> intro h
    · rw [←h,xor_twice]
    · rw [←h,xor_twice]

def pull {I E : Type} [Fintype I] [DecidableEq E] (f : I ↪ E) (Z : Finset E) : Finset I :=
  univ.filter fun i => f i∈Z

private theorem push_inter {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (f : I ↪ E) (W : Finset I) (Z : Finset E) : (W∩pull f Z).map f = W.map f ∩ Z := by
  ext e
  simp only [mem_map,mem_inter,mem_filter,pull,mem_univ,true_and]
  constructor
  · rintro ⟨i,⟨hi,hz⟩,rfl⟩; exact ⟨⟨i,hi,rfl⟩,hz⟩
  · rintro ⟨⟨i,hi,rfl⟩,hz⟩; exact ⟨i,⟨hi,hz⟩,rfl⟩

private theorem overlap {I J E : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq E]
    (f : I ↪ E) (g : J ↪ E) (W : Finset I) (R : Finset J) :
    (W∩pull f (R.map g)).card=(pull g (W.map f)∩R).card := by
  rw [←card_map f,push_inter,inter_comm,←push_inter,card_map,inter_comm]

private theorem occupied (s : Fin d → Word l) (right : Bool) (u : Word l) (W : Finset (Edge l d)) :
    (pull (port s right u) W).map (port s right u) = W.filter (fun e => endpoint s right e=u) := by
  ext e
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2,(at_vertex ..).mp rfl⟩
  · intro h
    obtain ⟨hz,eq⟩ := mem_filter.mp h
    have same := (at_vertex s right u e).mpr eq
    exact mem_map.mpr ⟨e.2,mem_filter.mpr ⟨mem_univ _,same ▸ hz⟩,same⟩

def mask (room : m≤2^l*d) (s : Fin d → Word l) (right : Bool) (u : Word l)
    (localRow : Ports d) : Finset (Fin m) :=
  pull (retained l d m room) (localRow.map (port s right u))

/-- The checks at both endpoints are shortened to exactly the first m physical
wire coordinates. No bound m≤P and no mixing or local-load premise is needed
when the two searches have returned their accepted data. -/
theorem distance {B mu : ℕ} (hB : 0<B) (hmu : 0 < mu) (hd : 0<d)
    (room : m≤2^l*d) {s : Fin d → Word l} {rows : Fin c → Ports d}
    (shiftOK : Biased s (100*B*mu)) (localOK : validLocal d (100*B*mu) rows)
    (W : Finset (Fin m)) (nz : W.Nonempty)
    (passes : ∀ side u r, Even (W∩mask room s side u (rows r)).card) :
    m ≤ (20000*B^2*mu^2)*W.card := by
  let f := retained l d m room
  let used := W.map f
  have load (side : Bool) (u : Word l) (hu : u∈used.image (endpoint s side)) :
      d ≤ (100*B*mu)*(used.filter (fun e => endpoint s side e=u)).card := by
    let g := port s side u
    let v := pull g used
    have id := occupied s side u used
    have card : v.card=(used.filter (fun e => endpoint s side e=u)).card := by
      rw [←id,card_map]
    obtain ⟨e,he,eq⟩ := mem_image.mp hu
    have nonempty : v.Nonempty := ⟨e.2,mem_filter.mpr ⟨mem_univ _,(at_vertex _ _ _ _).mpr eq ▸ he⟩⟩
    rw [←card]
    apply local_load (by positivity) hd rows localOK v nonempty
    intro r
    have check := passes side u r
    simpa only [mask,overlap] using check
  have bound := TannerDistance.shortened univ used row (col s) (subset_univ _) (nz.map (f:=f))
    m d (2^l) B mu room hd hB hmu (load false) (load true) (mixing s _ shiftOK)
  simpa [used] using bound

end
end ModeCount.TannerChecks
