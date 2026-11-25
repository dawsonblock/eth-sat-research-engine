import ModeCount.ActiveConstructor
import ModeCount.ScheduledBranch

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet RawLayout
open scoped Classical Polynomial

/-- A path starts at a bounded root. Its step has exactly the wire type,
precision and depth of the continuation in Active.polynomial. Allowing every
entry table of that child shape also covers every interpolation point and tuple. -/
inductive Reachable {F : twoIntegral[X]} {ell : ℕ} (C s lam : ℕ) : Input F ell → Prop
  | root (T : Input F ell) (depth : T.depth=0) (size : T.wires≤C*s)
      (pos : 0<T.p) (precision : T.p≤C*s) : Reachable C s lam T
  | child {T : Input F ell} (before : Reachable C s lam T) (D : Active T)
      (atA : D.a=aSched lam T.depth) (atU : D.u=uSched lam T.depth)
      (t ht ha) (g : Fin 64)
      (H : ChildNetwork {e // label (rowGroup T.graph (D.layout t ht ha).groups)
          (columnGroup T.graph (D.layout t ht ha).groups) e = g}
        {v // (D.layout t ht ha).groups v = g} D.P
        (Working F ell (nodePrecision T.wires D.a D.u T.p t))) :
      Reachable C s lam (childInput (T.depth+1) _ H)

def pathAllowance (C s lam d : ℕ) := C*s*(1+d*(40+8*lam))

private theorem previous_succ (lam d : ℕ) : aPrev lam (d+1)=aSched lam d := by
  simp [aPrev,aSched,sum_range_succ,Nat.mul_add]

private theorem next_precision {C s lam d M p : ℕ} (t : ℚ)
    (size : M≤C*s) (pos : 0<uSched lam d)
    (prec : p≤pathAllowance C s lam d * 2^aPrev lam d) :
    nodePrecision M (aSched lam d) (uSched lam d) p t ≤
      pathAllowance C s lam (d+1) * 2^aPrev lam (d+1) := by
  let a := aSched lam d
  let h := height M (uSched lam d)
  have hh : h≤4*(C*s) := by
    have huM : h < 3*M+1 := by
      dsimp [h,height]
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      have hmul := Nat.mul_le_mul_left (3*M) (show 1≤uSched lam d from pos)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have hA := aSched_le lam d
  have hprev : aPrev lam d≤a := by dsimp [a,aSched]; omega
  have h1 := prec.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) hprev))
  have h2 : 8*h*2^(a-(padicValRat 2 t).toNat) ≤ 8*h*2^a :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have h3 : 8*M*(a+1) ≤ 8*(C*s)*(lam+1) := Nat.mul_le_mul (by omega) (by dsimp [a]; omega)
  have h4 := Nat.le_mul_of_pos_right (8*M*(a+1)) (Nat.two_pow_pos a)
  have inc : pathAllowance C s lam d + 8*h + 8*M*(a+1) ≤ pathAllowance C s lam (d+1) := by
    unfold pathAllowance
    nlinarith
  rw [previous_succ]
  change p+(8*h*2^(a-(padicValRat 2 t).toNat)+8*M*(a+1)) ≤ _*2^a
  have bound := Nat.mul_le_mul_right (2^a) inc
  simp only [Nat.add_mul] at bound
  omega

/-- The root bounds propagate to every child and leaf. -/
theorem reachable_bounds {F : twoIntegral[X]} {ell C s lam : ℕ} {T : Input F ell}
    (reach : Reachable C s lam T) :
    T.wires*8^T.depth ≤ C*s ∧ 0<T.p ∧
    T.p ≤ pathAllowance C s lam T.depth * 2^aPrev lam T.depth := by
  induction reach with
  | root T hd hm hp hP => simpa [hd,pathAllowance,aPrev] using And.intro hm (And.intro hp hP)
  | @child T before D ha hu t ht hp g H ih =>
    obtain ⟨hm,hpos,hprec⟩ := ih
    have old : T.wires ≤ C*s :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0<8^T.depth)).trans hm
    have shrink := D.child_wire_bound t ht hp g
    dsimp only at shrink
    change _ * 8^(T.depth+1) ≤ C*s ∧ 0<nodePrecision _ _ _ _ _ ∧
      nodePrecision _ _ _ _ _ ≤ pathAllowance _ _ _ (T.depth+1)*2^aPrev _ (T.depth+1)
    constructor
    · rw [pow_succ,Nat.mul_comm (8^T.depth),← Nat.mul_assoc]
      apply le_trans (Nat.mul_le_mul_right _ _ ) hm
      change Fintype.card {e // label (rowGroup T.graph (D.layout t ht hp).groups)
        (columnGroup T.graph (D.layout t ht hp).groups) e=g} * 8 ≤ T.wires
      omega
    · constructor
      · unfold nodePrecision; omega
      · rw [ha,hu]
        exact next_precision t old (hu ▸ D.positive) hprec

/-- One cutoff works across all root graphs, paths, packet types and points.
Only being above the paper leaf threshold, and the local mode domain, are
needed here. No entering precision or depth invariant is supplied. -/
theorem reachable_retained (C : ℕ) (hc : 1≤C) :
    ∃ cutoff, ∀ lam ≥ cutoff, ∀ {F : twoIntegral[X]} {ell s : ℕ} {T : Input F ell}
    (reach : Reachable C s lam T) (hs : 0<s) (active : s≤T.wires*Nat.sqrt lam)
    {P : Type} [Fintype P] [DecidableEq P] (rg cg : T.E → Fin 64)
    (pkt : T.E → P) (sl : T.E → ℕ) (w : ℕ) (t : ℚ),
    let u := uSched lam T.depth
    let a := aSched lam T.depth
    let i := (padicValRat 2 t).toNat
    i<u → u≤a → u≤T.wires → 0<w → 0<Fintype.card P → Fintype.card P*2^a ≤ 3*T.wires →
    ((retained rg cg pkt sl i (nodePrecision T.wires a u T.p t) w).card:ℝ) ≤
        Real.exp (128*Real.pi*Real.sqrt 34*T.wires/Real.sqrt u) := by
  obtain ⟨limit,bound⟩ := uniform_scheduled_retained_bound.{0,0} C hc
  refine ⟨limit,?_⟩
  intro lam hl F ell s T reach hs active P _ _ rg cg pkt sl w t
  obtain ⟨hm,hp,prec⟩ := reachable_bounds reach
  have hd := depth_bound hs hm active (show Nat.sqrt lam ^ 2 ≤ lam by simpa [pow_two] using Nat.sqrt_le lam)
  have hsM := active.trans (Nat.mul_le_mul_left T.wires (Nat.sqrt_le_self lam))
  dsimp only
  intro hi hua huM hw hP hpack
  exact bound lam hl rg cg pkt sl T.depth s T.wires (pathAllowance C s lam T.depth)
    T.p w t hd hsM le_rfl hi hua huM prec hp hw hP hpack

end ModeCount.Creation
