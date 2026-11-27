import ModeCount.DirectedLayout
import ModeCount.PacketPreparation
import ModeCount.Valuation

namespace ModeCount.PacketPreparation
open Packet.Iterator
open scoped Classical
variable {A : Type*} [CommRing A]

/-- Use the signed derivative of the source grid and its modular odd inverse
at precisely the creation precision. -/
noncomputable def creationPoint (a p : ℕ) (t : ℤ) (z : A) : Point A :=
  ⟨a,val2 t,p,t,z,(SourceEntry.denominatorWord a p : A)⟩

private theorem slot_grid (q : Point A) (x y : ℕ) (hx : x < 2^q.a) (hy : y < 2^q.a) :
    offset x y ∈ grid q := by
  have hx' : (x : ℤ) < 2^q.a := by exact_mod_cast hx
  have hy' : (y : ℤ) < 2^q.a := by exact_mod_cast hy
  simp only [grid,Finset.mem_Ico,offset]
  omega

/-- The legal crossing bit and valuation of the node discharge both crossing
guards in the concrete kernel. -/
theorem slot_crossing (q : Point A) (x y : ℕ) (nonzero : q.t ≠ 0) (coord : q.i=val2 q.t)
    (sameBit : x / 2^q.i % 2 = y / 2^q.i % 2) :
    q.t-offset x y ≠ 0 ∧ val2 (q.t-offset x y) ≤ q.i := by
  obtain ⟨k,hk⟩ := odd_oddPart nonzero
  have form : q.t=2^q.i*(2*k+1) := by
    calc
      _ = 2^(val2 q.t)*oddPart q.t := eq_pow_mul_oddPart _
      _ = _ := by rw [coord,hk]
  have eq : q.t-offset x y = 2^q.i*(2*k+1)-(y:ℤ)+x := by
    unfold offset
    linear_combination form
  rw [eq]
  exact crossing_valuation (k:=k) sameBit

/-- The stronger mode weight is valid for the computed value, including
the Newton inversion. All slot and crossing hypotheses are geometric. -/
theorem computed_weight (q : Point A) (x : ℕ) (m : Mode) (char : (2:A)^q.p=0)
    (ht : q.t ∈ grid q) (nonzero : q.t≠0) (coord : q.i=val2 q.t)
    (level : q.i<q.a+1) (hx : x < 2^q.a) (hy : m.tile < 2^q.a)
    (sameBit : x / 2^q.i % 2 = m.tile / 2^q.i % 2) :
    (2:A)^(q.a+1-q.i+m.exponent) ∣ modeValue q x m := by
  obtain ⟨cross,hv⟩ := slot_crossing q x m.tile nonzero coord sameBit
  have hd := slot_grid q x m.tile hx hy
  rw [mode_exact q x m char ht hd cross]
  exact (Normalized.crossing (grid q) (q.a+1) q.i q.p 0 q.t (offset x m.tile) 0 q.z q.invOdd
    char level (Nat.zero_le _) cross hv hd (by simpa using hd)).1 m.exponent

/-- Construct the histogram traversal and prove its numerical coefficient
for every port list satisfying the default packet's slot geometry. -/
theorem creation_entry (a p : ℕ) (t : ℤ) (z : A) [DecidableEq A]
    (rows cols : List Port) (target sourced : List Mode)
    (char : (2:A)^p=0) (nonzero : t ≠ 0) (ht : t ∈ Finset.Ico (-(2:ℤ)^a) (2^a))
    (hr : ∀ r ∈ rows, r.1 < 2^a) (hm : ∀ m ∈ target, m.tile < 2^a)
    (hc : ∀ c ∈ cols, c.1 < 2^a)
    (sameBit : ∀ r ∈ rows, ∀ m ∈ target, r.1 / 2^(val2 t) % 2 = m.tile / 2^(val2 t) % 2) :
    let q := creationPoint a p t z
    let ps := target.map Mode.power
    ∃ ws, PacketTrace rows.length ps ws ∧
      (∀ r ∈ rows, ∀ c ∈ cols, offset r.1 c.1 ∈ grid q) ∧
      entry q rows cols target sourced ws =
        (∏ i : Fin rows.length, ∑ j : Fin (ps.length+1),
          MvPolynomial.monomial (digitDegree j) ((exactRow q cols target rows[i]).getD j.val 0) :
            MvPolynomial (Fin ps.length) A).coeff
          (Finsupp.equivFunOnFinite.symm (fun j : Fin ps.length => ps[j.val])) * exactSource q cols sourced := by
  dsimp only
  let q := creationPoint a p t z
  obtain ⟨ws,run⟩ := packet_trace_exists rows.length (target.map Mode.power)
  refine ⟨ws, run, fun r h c hc' => slot_grid q r.1 c.1 (hr r h) (hc c hc'), ?_⟩
  apply entry_exact q _ _ _ _ _ run char ht
  intro r h m hm'
  exact ⟨slot_grid q r.1 m.tile (hr r h) (hm m hm'),
         (slot_crossing q r.1 m.tile nonzero rfl (sameBit r h m hm')).1⟩

/-- In an active packet the row and the target tile have the same orientation.
This also applies to a padded target with no actual source columns. -/
theorem target_slot_bit {E P G : Type*} (d : DirectedLayout.Layout E P G)
    (k : P) (g : G) (edge : E) (tile : d.Tile g k)
    (packet : d.packet edge = k) (group : d.row edge = g) :
    d.slot edge / 2^d.i % 2 = tile.val.val / 2^d.i % 2 := by
  have row : d.pair k (d.orientation (d.slot edge)) = g := by simpa [DirectedLayout.Layout.row,packet] using group
  have src : d.pair k (!(d.orientation tile.val.val)) ≠ g := tile.property.2
  have same : d.orientation (d.slot edge) = d.orientation tile.val.val := by
    by_contra different
    have opp : (!(d.orientation tile.val.val)) = d.orientation (d.slot edge) := by
      cases h : d.orientation tile.val.val <;> cases h' : d.orientation (d.slot edge) <;> simp_all
    exact src ((congrArg (d.pair k) opp).trans row)
  unfold DirectedLayout.Layout.orientation at same
  have hx := Nat.mod_lt (d.slot edge / 2^d.i) (by decide : 0<2)
  have hy := Nat.mod_lt (tile.val.val / 2^d.i) (by decide : 0<2)
  by_cases h : d.slot edge / 2^d.i % 2 = 1
  · simp [h] at same
    omega
  · simp [h] at same
    omega

end ModeCount.PacketPreparation
