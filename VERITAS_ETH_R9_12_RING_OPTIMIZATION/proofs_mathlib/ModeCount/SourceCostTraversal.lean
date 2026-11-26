import ModeCount.PaddedCallCost
import ModeCount.TotalCost
import ModeCount.SourceCostExpressions

namespace ModeCount.SourceCost
open Finset Hermite Creation PythonOdometer Real

/-- List semantics of range(-L,L) with the zero node omitted. -/
def nodes (a : ℕ) : List ℚ :=
  (((List.range (2^(a+1))).filter (fun j => j != 2^a)).map (point (2^a)))

theorem nodes_grid (a : ℕ) : (nodes a).toFinset = grid (a+1) (2^a) := by
  ext t
  simp [nodes,grid,and_comm]

theorem nodes_distinct (a : ℕ) : (nodes a).Nodup := by
  apply (List.nodup_range.filter _).map
  intro x y h
  unfold point at h
  exact_mod_cast (show (x:ℤ)=(y:ℤ) by exact sub_left_inj.mp (by exact_mod_cast h : (x:ℤ)-2^a=(y:ℤ)-2^a))

/-- Addresses of solve_child invocations, in node, interpolation-index,
odometer and group order. The list is a trace specification, not storage
allocated by the executor. -/
structure Address where
  t : ℚ
  index : ℕ
  beta : List ℕ
  group : ℕ

def pointVisits (t : ℚ) (degree : ℕ) (rows : List (List ℕ)) : List Address :=
  (List.range (SourceCostExpr.samples degree)).flatMap fun z =>
    rows.flatMap fun beta =>
      (List.range SourceCostExpr.groups).map fun g => ⟨t,z,beta,g⟩

private theorem constant_rows {A B : Type*} (xs : List A) (emit : A → List B)
    (width : ℕ) (uniform : ∀ x, (emit x).length=width) :
    (xs.flatMap emit).length=xs.length*width := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,uniform,Nat.succ_mul,Nat.add_comm]

theorem pointVisits_length (t : ℚ) (d : ℕ) (bs : List (List ℕ)) :
    (pointVisits t d bs).length=(d+1)*bs.length*64 := by
  unfold pointVisits SourceCostExpr.samples SourceCostExpr.groups
  rw [constant_rows _ _ (bs.length*64) (by
    intro z
    exact constant_rows _ _ _ (by simp)), List.length_range, Nat.mul_assoc]

noncomputable def addresses {F ell} {T : Input F ell} (D : Active T)
    (cross : ℕ → D.P → Bool) (strong : Bool) : List Address :=
  (nodes D.a).flatMap fun t =>
    let i := (padicValRat 2 t).toNat
    if i<D.u then
      let channels := (univ.filter (fun k => cross i k)).card * 2^(i+1)
      let w := if strong then D.a+1-i else 1
      let p := Creation.nodePrecision T.wires D.a D.u T.p t
      pointVisits t (SourceCostExpr.degree T.wires (SourceCostExpr.width D.a)) (enum (weights channels w p) p)
    else []

theorem addresses_length {F ell} {T : Input F ell} (D : Active T)
    (cross : ℕ → D.P → Bool) (strong : Bool) :
    (addresses D cross strong).length = paddedCalls D cross strong := by
  unfold addresses paddedCalls
  rw [List.length_flatMap, ← nodes_grid, List.sum_toFinset _ (nodes_distinct _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases active : (padicValRat 2 t).toNat < D.u <;> simp [active,pointVisits_length,SourceCostExpr.degree,SourceCostExpr.width,pow_succ,Nat.mul_comm]

/-- Execute the specified primitive child requests in order, recording each
returned child tree. A failing child returns no completed child list. -/
def gather {ε : Type*} (child : Address → Except ε CallTree) :
    List Address → Except ε (List CallTree)
  | [] => .ok []
  | x::xs => do
    let t ← child x
    let ts ← gather child xs
    return t::ts

theorem gather_success {ε : Type*} {child : Address → Except ε CallTree}
    {xs : List Address} {ts : List CallTree} (h : gather child xs=.ok ts) :
    List.Forall₂ (fun x t => child x=.ok t) xs ts := by
  induction xs generalizing ts with
  | nil =>
    have eq : []=ts := Except.ok.inj h
    subst ts
    exact .nil
  | cons x xs ih =>
    cases hc : child x with
    | error e => simp [gather,hc,Bind.bind,Except.bind] at h
    | ok t =>
      cases hs : gather child xs with
      | error e => simp [gather,hc,hs,Bind.bind,Except.bind] at h
      | ok ys =>
        simp only [gather,hc,hs,Bind.bind,Except.bind] at h
        have eq : t::ys=ts := Except.ok.inj h
        subst ts
        exact .cons hc (ih hs)

theorem completed_arity {F ell ε} {T : Input F ell} (D : Active T)
    (cross : ℕ → D.P → Bool) (strong : Bool) (child : Address → Except ε CallTree)
    (ts : List CallTree) (h : gather child (addresses D cross strong)=.ok ts) :
    ts.length=paddedCalls D cross strong := by
  rw [← addresses_length]
  exact (gather_success h).length_eq.symm

/-- A complete sequence read from the source odometer has precisely the
reference rows in their reference order. This accounts for the exhausting
scan and does not assume independent callback costs. -/
private theorem complete_unique {α : Type*} (step : α → Option α) (xs ys : List α)
    (start : Option α) (x : Odometer.Walk step start xs none)
    (y : Odometer.Walk step start ys none) : xs=ys := by
  induction xs generalizing ys start with
  | nil =>
    cases ys with
    | nil => rfl
    | cons v ys =>
      have e : start=none := x
      cases e.symm.trans y.1
  | cons v xs ih =>
    cases ys with
    | nil =>
      have e : start=none := y
      cases e.symm.trans x.1
    | cons w ys =>
      have eq : v=w := Option.some.inj (x.1.symm.trans y.1)
      subst w
      exact congrArg (v :: ·) (ih ys (step v) x.2 y.2)

theorem pointVisits_stream (ws : List ℕ) (p : ℕ) (pos : ∀ w∈ws,0<w) (hp : 0<p)
    (xs : List (List ℕ × ℕ))
    (hx : Odometer.Walk (step ws p) (some (List.replicate ws.length 0,0)) xs none)
    (t : ℚ) (d : ℕ) :
    pointVisits t d (xs.map Prod.fst)=pointVisits t d (enum ws p) := by
  rw [complete_unique _ _ _ _ hx (stream ws pos p hp)]
  simp [List.map_map,Function.comp_def]

theorem completed_bound (C : ℕ) (hc : 1≤C) :
    ∃ limit, ∀ lam ≥ limit, ∀ {F ell s ε} {T : Input F ell} (D : Active T)
      (cross : ℕ → D.P → Bool) (strong : Bool),
    D.a=aSched lam T.depth → D.u=uSched lam T.depth → Reachable C s lam T →
    0<s → 0<lam → leafLimit s lam<T.wires →
    ∀ (child : Address → Except ε CallTree) (ts : List CallTree),
    gather child (addresses D cross strong)=.ok ts →
    (ts.length : ℝ) ≤ (2^(D.a+1):ℕ) * ((T.wires*(2^(D.a+1)-1)+1 : ℕ):ℝ) *
       64 * exp ((2*π*√34) * (2^10*C*s/√lam) * (√2/8)^T.depth) := by
  obtain ⟨cut,bound⟩ := padded_calls_bound C hc
  refine ⟨cut,?_⟩
  intro lam hl F ell s ε T D cross strong ha hu reach hs hlpos active child ts h
  rw [completed_arity D cross strong child ts h]
  refine (bound lam hl D cross strong ha hu reach hs hlpos active).trans ?_
  have size := (reachable_bounds reach).1
  have geo := depth_exponent (C:=(C:ℝ)) (s:=(s:ℝ)) hlpos (hu ▸ D.positive)
    (show (T.wires:ℝ)*8^T.depth≤(C:ℝ)*s by exact_mod_cast size)
  rw [←hu] at geo
  rw [show 2*π*√34*(T.wires:ℝ)/√(D.u)=(2*π*√34)*((T.wires:ℝ)/√D.u) by ring,
    mul_right_comm _ _ (64:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  rw [mul_assoc (2*π*√34)]
  exact mul_le_mul_of_nonneg_left geo (by positivity)

end ModeCount.SourceCost
