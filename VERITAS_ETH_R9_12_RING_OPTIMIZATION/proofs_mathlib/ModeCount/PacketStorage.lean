import ModeCount.ProducedBuckets

namespace ModeCount.PacketOrdinal
open Finset WholeWord
variable {m a : ℕ} {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (edges : Fin m → Edge R C) (vs : List (R ⊕ C)) (i : Fin a)

include i in
theorem record_slot_unique (k) (s : ℕ) (x y : Fin m)
    (hx : (s,x)∈records edges vs a k) (hy : (s,y)∈records edges vs a k) : x=y := by
  obtain ⟨px,sx⟩ := (records_exact edges vs i _ _ _).mp hx
  obtain ⟨py,sy⟩ := (records_exact edges vs i _ _ _).mp hy
  exact packed_injective edges vs i (Prod.ext (px.trans py.symm) (sx.trans sy.symm))

theorem packet_length (k) : (records edges vs a k).length =
    (univ.filter fun e => (packed edges vs i).packet e=k).card := by
  let ws := (records edges vs a k).map Prod.snd
  have eq : ws.toFinset = univ.filter fun e => (packed edges vs i).packet e=k := by
    ext e
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [←records_cover edges vs i k e]
    constructor
    · intro h
      obtain ⟨⟨sl,f⟩,mem,rfl⟩ := List.mem_map.mp h
      exact ⟨sl,mem⟩
    · rintro ⟨sl,h⟩; exact List.mem_map.mpr ⟨(sl,e),h,rfl⟩
  rw [←eq,List.toFinset_card_of_nodup (records_nd edges vs a k),List.length_map]

include i in
theorem inventory_entries :
    ∑ k, (records edges vs a k).length = m := by
  simp_rw [packet_length edges vs i]
  simpa using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m)) univ (packed edges vs i).packet

include i in
theorem entry_widths (k s e) (present : (s,e) ∈ records edges vs a k) :
    s<2^a ∧ e.val<2^(m.log2+1) := by
  obtain ⟨_,atSlot⟩ := (records_exact edges vs i _ _ _).mp present
  refine ⟨atSlot ▸ packed_within edges vs i e,?_⟩
  have nz : m≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt e.isLt)
  exact e.isLt.trans ((Nat.log2_lt nz).mp (Nat.lt_succ_self _))

include i in
/-- Logical fixed-width bits for the two fields in all occupied tuples, exclusive
of keys, packet headers, collection overhead, and temporary sort storage. -/
theorem payload_bits :
    ∑ k, (records edges vs a k).length*(a+(m.log2+1)) = m*(a+(m.log2+1)) := by
  rw [←Finset.sum_mul,inventory_entries edges vs i]

/-- Count all occupied records simultaneously retained along a depth-first branch.
The count in each individual frame is supplied by `inventory_entries`. -/
theorem branch_entries (root : ℕ) (descendants : List ℕ)
    (path : (root :: descendants).IsChain (fun x y => 32*y ≤ 3*x)) :
    29*(root :: descendants).sum ≤ 32*root := by
  induction descendants generalizing root with
  | nil => simp; omega
  | cons child rest ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp path
    have bound := ih child tail
    change 29*(root+(child :: rest).sum) ≤ 32*root
    omega

/-- The actual group selected from a constructed parent extends any such
branch, using the packing theorem for its wire identities. -/
theorem constructed_branch {Δ : ℕ} (nd : vs.Nodup) (all : ∀ v,v∈vs)
    (rows : ∀ x,(univ.filter fun e => (edges e).1=x).card≤Δ)
    (cols : ∀ y,(univ.filter fun e => (edges e).2=y).card≤Δ)
    (large : 2*((64^a)^2)^2*Δ ≤ m) (room : 2^a*(64^a)^2 ≤ m) (active : 0 < m)
    (g : Fin 64) (rest : List ℕ) :
    let d := packed edges vs i
    let child := Fintype.card {e : Fin m ⊕ Fin m // RawLayout.label d.row d.col e=g}
    (child :: rest).IsChain (fun x y => 32*y ≤ 3*x) →
      29*(m :: child :: rest).sum ≤ 32*m := by
  dsimp only
  intro path
  exact branch_entries _ _ (List.isChain_cons_cons.mpr
    ⟨(constructed_decrease edges vs nd all rows cols large room active i g).2.1,path⟩)

end ModeCount.PacketOrdinal
