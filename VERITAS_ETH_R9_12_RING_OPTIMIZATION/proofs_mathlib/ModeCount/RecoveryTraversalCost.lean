import ModeCount.SourceCostTree
import ModeCount.WordRecovery
import ModeCount.BitCost
import ModeCount.PathStorage

namespace ModeCount.SourceCost
open Creation Hermite Finset PythonOdometer

/-- Horner iterations plus transitions after the first weight, on the actual
active grid. The reciprocal-factor convolution has a separate cost. -/
noncomputable def weightSteps {F ell} {T : Input F ell} (D : Active T) :=
  ∑ t ∈ grid (D.a+1) (2^D.a),
    let q := taper D.u (height T.wires D.u) t
    q + (q-1)

/-- The multiplicity fits the point grid, the zero tuple is always visited,
and each tuple makes all 64 child requests. -/
theorem weightSteps_arity {F ell} {T : Input F ell} (D : Active T)
    (cross : ℕ → D.P → Bool) (strong : Bool) (hp : 0<T.p) :
    32*weightSteps D ≤ (addresses D cross strong).length := by
  rw [addresses_length, weightSteps, Finset.mul_sum]
  unfold paddedCalls
  apply sum_le_sum
  intro t _
  let i := (padicValRat 2 t).toNat
  by_cases hi : i<D.u
  · simp only [show (padicValRat 2 t).toNat < D.u from hi, ite_true]
    let w := if strong then D.a+1-i else 1
    have hw : 0<w := by dsimp [w]; split <;> have := D.depthBound <;> omega
    let c := (univ.filter (fun k => cross i k)).card*2^(i+1)
    let p := Creation.nodePrecision T.wires D.a D.u T.p t
    have pos : 0<p := by dsimp [p,Creation.nodePrecision]; omega
    have hasTuple := one_le_length_enum (slots_positive c w p hw) pos
    let samples := T.wires*(2^(D.a+1)-1)+1
    have one := Nat.le_mul_of_pos_right samples hasTuple
    have fit := taper_fits T.wires D.a D.u D.positive D.depthBound D.sizeBound t
    change 32*(_+(_-1)) ≤ samples*(enum (weights c w p) p).length*64
    change _ ≤ samples at fit
    omega
  · have hz : D.u-(padicValRat 2 t).toNat=0 := by change D.u-i=0; omega
    simp [show ¬(padicValRat 2 t).toNat < D.u from hi, taper, hz]

/-- The fold sums costs for *occurrences*, including identical subtrees. -/
inductive WeightLedger : CallTree → ℕ → Prop where
  | leaf : WeightLedger (.node []) 0
  | active {F ell} {T : Input F ell} (D : Active T) (hp : 0<T.p)
      (cross : ℕ → D.P → Bool) (strong : Bool) (tree : Address → CallTree)
      (ticks : Address → ℕ)
      (children : ∀ x∈addresses D cross strong, WeightLedger (tree x) (ticks x)) :
      WeightLedger (.node ((addresses D cross strong).map tree))
        (weightSteps D + ((addresses D cross strong).map ticks).sum)

private theorem child_precision {F ell} {T U : Input F ell} {D : Active T} {x : Address}
    (child : ChildAt D x U) (hp : 0<T.p) : 0<U.p := by
  cases child
  exact Nat.add_pos_left hp _

/-- Build a ledger using the very same active node, address order, and
descendant executions as the supplied traversal. No per-node price oracle. -/
theorem execution_weightLedger {F ell s lam} {T : Input F ell} {tree : CallTree}
    (run : Execution s lam T tree) (hp : 0<T.p) : ∃ k, WeightLedger tree k := by
  classical
  induction run with
  | leaf => exact ⟨_,.leaf⟩
  | active D ha hu above cross strong next tree shape children ih =>
    let cost := fun x => if h : x∈addresses D cross strong then
      Classical.choose (ih x h (child_precision (shape x h) hp)) else 0
    have certified (x) (hx : x∈addresses D cross strong) : WeightLedger (tree x) (cost x) := by
      simpa [cost,hx] using Classical.choose_spec (ih x hx (child_precision (shape x hx) hp))
    exact ⟨_,.active D hp cross strong tree cost certified⟩

private theorem sum_children (xs : List Address) (tree : Address → CallTree)
    (ticks : Address → ℕ) (h : ∀ x∈xs, 32*ticks x+1≤(tree x).size) :
    32*(xs.map ticks).sum+xs.length ≤ CallTree.sizeList (xs.map tree) := by
  induction xs with
  | nil => simp [CallTree.sizeList]
  | cons x xs ih =>
    have hd := h x List.mem_cons_self
    have tl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, CallTree.sizeList]
    omega

theorem weightSteps_tree {tree : CallTree} {ticks : ℕ} (log : WeightLedger tree ticks) :
    32*ticks+1 ≤ tree.size := by
  induction log with
  | leaf => decide
  | active D hp cross strong tree ticks children ih =>
    have arity := weightSteps_arity D cross strong hp
    have sub := sum_children _ tree ticks ih
    simp only [CallTree.size]
    omega

/-- The scheduled call bound now applies to these actual arithmetic-loop
iterations throughout a completed modeled run. -/
theorem scheduled_weightSteps (C : ℕ) (hc : 1≤C) :
    ∃ cut, ∀ lam ≥ cut, ∀ {F ell s} {T : Input F ell} {tree : CallTree} {ticks : ℕ},
    2^(lam-1) ≤ s → s ≤ 2^lam → T.depth=0 → Reachable C s lam T →
    Execution s lam T tree → WeightLedger tree ticks →
    (32*(ticks:ℝ)+1) ≤ Real.exp ((2^11*(2*Real.pi*Real.sqrt 34)*C+1)*s/Real.sqrt (lam:ℝ)) := by
  obtain ⟨cut,bound⟩ := execution_calls C hc
  refine ⟨cut,?_⟩
  intro lam hl F ell s T tree ticks lo hi root reach run log
  have total : 32*(ticks:ℝ)+1 ≤ (tree.size:ℝ) := by exact_mod_cast weightSteps_tree log
  exact total.trans (bound lam hl lo hi root reach run)

theorem frame_weight_slots (M u : ℕ) (t : ℚ) (hm : u≤M) : taper u (height M u) t≤4*M := by
  have h := Nat.mul_le_mul_left (height M u) (Nat.sub_le u (padicValRat 2 t).toNat)
  have cap : height M u * u ≤ 3*M+u-1 := Nat.div_mul_le_self _ _
  unfold taper
  omega

/-- At a child callback the caller holds the complete tuple for its own
interpolation node. Stop at any depth, including inside a leaf. -/
inductive Suspended {F ell} : Input F ell → ℕ → Prop where
  | stop (T) : Suspended T 0
  | descend {T U : Input F ell} (D : Active T) (x : Address)
      (edge : ChildAt D x U) {below : ℕ} (path : Suspended U below) :
      Suspended T (taper D.u (height T.wires D.u) x.t + below)

/-- A bound on weight tuple slots simultaneously held at child callbacks.
The decrease follows from the child constructor, independently of branching. -/
theorem suspended_weight_slots {F ell} {T : Input F ell} {slots : ℕ}
    (path : Suspended T slots) : 29*slots ≤ 128*T.wires := by
  induction path with
  | stop => simp
  | @descend T U D x edge below path ih =>
    have localSlots := frame_weight_slots T.wires D.u x.t D.sizeBound
    have shrink : 32*U.wires≤3*T.wires := by
      cases edge with
      | created t ht ha index beta g H => exact D.child_wire_bound t ht ha g
    omega

private theorem index_fits {F ell} {T : Input F ell} (D : Active T)
    (cross : ℕ → D.P → Bool) (strong : Bool) (x : Address)
    (occurs : x ∈ addresses D cross strong) :
    x.index < T.wires*(2^(D.a+1)-1)+1 := by
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp occurs
  dsimp only at h
  split at h
  · unfold pointVisits at h
    obtain ⟨z,hz,rows⟩ := List.mem_flatMap.mp h
    obtain ⟨beta,hb,groups⟩ := List.mem_flatMap.mp rows
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp groups
    subst x
    simpa [SourceCostExpr.samples,SourceCostExpr.degree,SourceCostExpr.width,pow_succ,Nat.mul_comm]
      using List.mem_range.mp hz
  · simp_all

/-- Normalized coefficient payload of the polynomial and Newton basis at a
child request. At index i the former has i jets and the latter i+1 scalars. -/
def newtonBits (index ell e precision : ℕ) :=
  (index*ell+(index+1))*e*precision

inductive NewtonStack {F ell} (lam : ℕ) : Input F ell → ℕ → Prop where
  | stop (T) : NewtonStack lam T 0
  | descend {T U : Input F ell} (D : Active T) (ha : D.a=aSched lam T.depth)
      (hu : D.u=uSched lam T.depth) (cross : ℕ → D.P → Bool) (strong : Bool)
      (x : Address) (occurs : x∈addresses D cross strong) (edge : ChildAt D x U)
      {below : ℕ} (path : NewtonStack lam U below) :
      NewtonStack lam T (newtonBits x.index ell (4*lam) U.p + below)

def newtonCap (C s : ℕ) :=
  (4*s+1)*(C*s+1)*(8*s)*(C*s*(1+C*s*(40+16*s))*(2*s))

/-- Polynomial total payload along the entire suspended stack, starting at
any reachable input. Derive the precision, sample index, and child size
from the scheduled construction. -/
theorem suspended_newton_bits {F ell C s lam} {T : Input F ell} {bits : ℕ}
    (path : NewtonStack lam T bits) (access : Reachable C s lam T)
    (lo : 2^(lam-1) ≤ s) (jets : ell ≤ C*s) :
    29*bits ≤ 32*T.wires*newtonCap C s := by
  have p2 : 2^lam≤2*s := by
    cases lam with
    | zero => simp at lo ⊢; omega
    | succ n => simp only [Nat.succ_sub_one,pow_succ] at *; omega
  induction path with
  | stop => simp
  | @descend T U D ha hu cross strong x occurs edge below path ih =>
    have visit : Reachable C s lam U := by
      cases edge with
      | created t ht active idx b g H => exact .child access D ha hu t ht active g H
    have prec := reachable_precision_space visit lo
    have size : 32*U.wires≤3*T.wires := by
      cases edge with
      | created t ht active idx b g H => exact D.child_wire_bound t ht active g
    have width : 2^D.a ≤ 2*s := (Nat.pow_le_pow_right (by decide) (ha ▸ aSched_le _ _)).trans p2
    have fit := index_fits D cross strong x occurs
    rw [pow_succ] at fit
    have hm := D.positive.trans_le D.sizeBound
    have idx : x.index+1 ≤ T.wires*(4*s+1) := by
      have h := Nat.mul_le_mul_left T.wires (show 2^D.a*2-1≤4*s by omega)
      rw [Nat.mul_add,Nat.mul_one]; omega
    have scaled := Nat.mul_le_mul (Nat.le_of_succ_le idx) jets
    have length : x.index*ell+(x.index+1) ≤ T.wires*(4*s+1)*(C*s+1) := by
      rw [Nat.mul_add,Nat.mul_one]; omega
    have ext : 4*lam≤8*s := by have := Nat.lt_two_pow_self (n:=lam); omega
    have localBits : newtonBits x.index ell (4*lam) U.p ≤ T.wires*newtonCap C s := by
      simpa only [newtonBits,newtonCap,Nat.mul_assoc] using
        Nat.mul_le_mul (Nat.mul_le_mul length ext) prec
    have tail := ih visit
    have reduced := Nat.mul_le_mul_right (newtonCap C s) size
    rw [Nat.mul_assoc,Nat.mul_assoc] at reduced
    rw [Nat.mul_assoc] at tail ⊢
    omega

end ModeCount.SourceCost
