import ModeCount.IteratorResources
import ModeCount.PrescribedSchedule

namespace ModeCount.Creation
open Finset Real Hermite PythonOdometer
open scoped Classical

/-- Visits in recover, interpolate_values, Domain.tuples and point_contraction.
The per-node predicate selects crossing padded packets by their pattern.
A padded packet need not contain a real wire. -/
noncomputable def paddedCalls {F ell} {T : Input F ell} (D : Active T)
    (cross : ℕ → D.P → Bool) (strong : Bool) : ℕ :=
  ∑ t ∈ grid (D.a+1) (2^D.a),
    let i := (padicValRat 2 t).toNat
    if i<D.u then
      let c := (univ.filter (fun k => cross i k)).card * 2^(i+1)
      let w := if strong then D.a+1-i else 1
      let p := nodePrecision T.wires D.a D.u T.p t
      (T.wires*(2^(D.a+1)-1)+1) * (enum (weights c w p) p).length * 64
    else 0

/-- Uniform in packet occupancy and both supported weight policies. This
bounds all requested child calls, including products that evaluate to zero. -/
theorem padded_calls_bound (C : ℕ) (hc : 1≤C) :
    ∃ limit, ∀ lam ≥ limit, ∀ {F ell s} {T : Input F ell} (D : Active T)
      (cross : ℕ → D.P → Bool) (strong : Bool),
    D.a=aSched lam T.depth → D.u=uSched lam T.depth → Reachable C s lam T →
    0<s → 0<lam → leafLimit s lam<T.wires →
    (paddedCalls D cross strong : ℝ) ≤ (2^(D.a+1):ℕ) *
      ((T.wires*(2^(D.a+1)-1)+1 : ℕ):ℝ) * exp (2*π*√34*T.wires/√D.u) * 64 := by
  obtain ⟨cut,bnd⟩ := scheduled_vectors C hc
  refine ⟨cut,?_⟩
  intro lam hl F ell s T D cross strong ha hu reach hs hlpos active
  obtain ⟨hm,hpos,hprec⟩ := reachable_bounds reach
  have hr := Nat.sqrt_pos.mpr hlpos
  have size : s≤T.wires*lam.sqrt := by
    have := (Nat.div_lt_iff_lt_mul hr).mp active
    omega
  have depth := depth_bound hs hm size (show lam.sqrt^2≤lam by simpa [pow_two] using Nat.sqrt_le lam)
  let Q := T.wires*(2^(D.a+1)-1)+1
  let B := exp (2*π*√34*T.wires/√D.u)
  let nodes := grid (D.a+1) (2^D.a)
  have per (t : ℚ) (hi : (padicValRat 2 t).toNat<D.u) :
      let i := (padicValRat 2 t).toNat
      let w := if strong then D.a+1-i else 1
      let p := nodePrecision T.wires D.a D.u T.p t
      ((enum (weights ((univ.filter (fun k => cross i k)).card*2^(i+1)) w p) p).length:ℝ) ≤ B := by
    dsimp only
    have width := D.depthBound
    let i := (padicValRat 2 t).toNat
    let w := if strong then D.a+1-i else 1
    have hw : 0<w := by dsimp [w,i]; split_ifs <;> omega
    have pack := D.packing
    have count := bnd lam hl T.depth s T.wires (pathAllowance C s lam T.depth)
      T.p w (Fintype.card D.P) (univ.filter (fun k => cross i k)).card t
      depth (size.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _))) le_rfl
      (hu ▸ hi) (ha ▸ hu ▸ width) (hu ▸ D.sizeBound) hprec hpos hw
      (Finset.card_filter_le .. |>.trans (by simp)) (ha ▸ pack)
    simpa only [←ha,←hu,B,i,w] using count
  have hcard : nodes.card≤2^(D.a+1) :=
    card_image_le.trans ((card_le_card (erase_subset _ _)).trans (card_range _).le)
  unfold paddedCalls
  push_cast
  calc
    _ ≤ ∑ _t ∈ nodes, (Q:ℝ)*B*64 := by
      apply sum_le_sum
      intro t _
      by_cases hi : (padicValRat 2 t).toNat < D.u
      · simp only [hi, ite_true, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        simpa only [Q, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (per t hi) (Nat.cast_nonneg Q))
            (by norm_num : (0:ℝ)≤64)
      · simp only [hi, ite_false, Nat.cast_zero]
        dsimp [B]; positivity
    _ = (nodes.card:ℝ)*((Q:ℝ)*B*64) := by simp
    _ ≤ (2^(D.a+1):ℕ)*((Q:ℝ)*B*64) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp [B]; positivity)
    _ = _ := by dsimp [B,Q]; push_cast; ring

end ModeCount.Creation
