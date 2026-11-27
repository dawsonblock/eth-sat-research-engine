import ModeCount.PythonOdometer
import ModeCount.PacketPreparationCost
import ModeCount.PacketPreparationGeometry

namespace ModeCount.PreparedEntry
open PacketPreparation PreparationCost Packet.Iterator
open scoped Classical

/-- Pair the value with the work ledger for the very same source-zero
decision and affine table. The repr callback reads one scalar register array.
Its conversion cost is outside the register ledger. -/
def evaluate {A : Type*} [CommRing A] [DecidableEq A] (q : Point A)
    (rows cols : List Port) (target sourced : List Mode)
    (e taps : ℕ) (tap : ℕ → ℕ) (repr : A → ℕ → ℤ) (indices indexPrice wordPrice : ℕ)
    (ws : List Word) : A × ℕ :=
  (entry q rows cols target sourced ws,
   work q.p e taps tap (fun i j => repr (cell (rows.map (makeRow q cols target)) i j))
     indices indexPrice wordPrice q.t (SourceEntry.roots q.a) rows cols target sourced
     (2^(q.i+1)) (decide (source q cols sourced=0)) ws)

/-- A single traversal computed from the requested histogram yields the
affine coefficient and satisfies the scheduled arithmetic bound. Neither
the emitted words, the digit table nor the outcome of a guard are inputs. -/
theorem coefficient_and_work {A : Type*} [CommRing A] [DecidableEq A]
    (a p : ℕ) (t : ℤ) (z : A) (rows cols : List Port) (target sourced : List Mode)
    (e taps : ℕ) (tap : ℕ → ℕ) (repr : A → ℕ → ℤ) (indices ip wp B : ℕ)
    (char : (2:A)^p=0) (nonzero : t≠0) (ht : t ∈ Finset.Ico (-(2:ℤ)^a) (2^a))
    (hr : ∀ r ∈ rows, r.1 < 2^a) (hc : ∀ c ∈ cols, c.1 < 2^a)
    (hm : ∀ m ∈ target, m.tile < 2^a)
    (sameBit : ∀ r ∈ rows, ∀ m ∈ target, r.1 / 2^(val2 t) % 2 = m.tile / 2^(val2 t) % 2)
    (targetBits : ∀ m ∈ target, m.exponent.size ≤ B)
    (sourceBits : ∀ m ∈ sourced, m.power.size ≤ B ∧ m.exponent.size ≤ B) (tapsFit : taps ≤ e)
    {s lam depth : ℕ} (hl : 64 ≤ lam) (low : 2^(lam-1) ≤ s) (high : s ≤ 2^lam)
    (widthFits : rows.length ≤ 2^aSched lam depth) :
    let q := creationPoint a p t z
    let ps := target.map Mode.power
    ∃ ws, PacketTrace rows.length ps ws ∧
      let result := evaluate q rows cols target sourced e taps tap repr indices ip wp ws
      result.1 =
        (∏ i : Fin rows.length, ∑ j : Fin (ps.length+1),
          MvPolynomial.monomial (digitDegree j) ((exactRow q cols target rows[i]).getD j.val 0) :
            MvPolynomial (Fin ps.length) A).coeff
          (Finsupp.equivFunOnFinite.symm (fun j : Fin ps.length => ps[j.val])) * exactSource q cols sourced ∧
      (result.2 : ℝ) ≤
        (fixedWork p e (2^(a+1)) rows.length cols.length target.length sourced.length B indices ip wp : ℝ) +
        Real.exp ((s:ℝ)/Real.sqrt lam)*(perWord p e rows.length ip : ℝ) := by
  dsimp only
  let q := creationPoint a p t z
  obtain ⟨ws,run,_,value⟩ := creation_entry a p t z rows cols target sourced char nonzero ht hr hm hc sameBit
  refine ⟨ws,run,value,?_⟩
  have length : (SourceEntry.roots a).length = 2^(a+1) := by simp [SourceEntry.roots]
  change (work p e taps tap _ indices ip wp t (SourceEntry.roots a) rows cols target sourced _ _ ws : ℝ) ≤ _
  rw [←length]
  exact scheduled_work (cols:=cols) run p e taps tap _ indices ip wp t (SourceEntry.roots a) _ _ B
    targetBits sourceBits tapsFit hl low high widthFits

private theorem digit_le_used (weights beta : List ℕ) (lengths : beta.length = weights.length)
    (positive : ∀ w ∈ weights, 0<w) (b : ℕ) (mem : b ∈ beta) : b ≤ wsum weights beta := by
  induction weights generalizing beta with
  | nil =>
    have h : beta=[] := by simpa using lengths
    simp [h] at mem
  | cons w ws ih =>
    cases beta with
    | nil => simp at mem
    | cons k ks =>
      have tailLen : ks.length=ws.length := by simpa using lengths
      have hw := positive w List.mem_cons_self
      have lower : k ≤ w*k := by simpa using Nat.mul_le_mul_right k (show 1≤w by omega)
      rw [wsum]
      rcases List.mem_cons.mp mem with rfl | tail
      · omega
      · exact (ih ks tailLen (fun x hx => positive x (List.mem_cons_of_mem _ hx)) tail).trans
          (Nat.le_add_left ..)

/-- Every beta lookup performed by the nested loops for this packet is
in range and fits the same precision used for source powers. A channel
is addressed as b * (packets*stride) + rank*stride + tile. -/
theorem scanned_digit {packets stride rank tile b p first : ℕ} {beta : List ℕ}
    (pos : 0<first) (hr : rank<packets) (hy : tile<stride) (hb : b<p-first)
    (emitted : beta ∈ enum (PythonOdometer.weights (packets*stride) first p) p) :
    let j := b*(packets*stride)+rank*stride+tile
    ∃ live : j<beta.length, beta[j].size ≤ p.size ∧ b.size ≤ p.size := by
  dsimp only
  have weightsPos := PythonOdometer.slots_positive (packets*stride) first p pos
  obtain ⟨lengths,used⟩ := (mem_enum weightsPos).mp emitted
  have count : beta.length = (packets*stride)*(p-first) := by
    simpa [PythonOdometer.weights] using lengths
  have within : rank*stride+tile < packets*stride := by
    have h := Nat.mul_le_mul_right stride hr
    rw [Nat.succ_mul] at h
    omega
  have layer := Nat.mul_le_mul_right (packets*stride) hb
  rw [Nat.succ_mul,Nat.mul_comm (p-first)] at layer
  have index : b*(packets*stride)+rank*stride+tile<beta.length := by omega
  refine ⟨index,Nat.size_le_size ?_,Nat.size_le_size (by omega)⟩
  exact (digit_le_used _ _ lengths weightsPos _ (List.getElem_mem ..)).trans used.le

end ModeCount.PreparedEntry
