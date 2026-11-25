import ModeCount.AssignedPackets
import ModeCount.RecursiveContraction
import ModeCount.WorkingGrid

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet PacketAddress
open scoped Classical Polynomial

private theorem active_coordinate (a u h : ℕ) (t : ℚ) (ht : t ∈ grid (a+1) (2^a))
    (positive : 0<taper u h t) (hu : u≤a) :
    let d := signedNode (2^a) (nodeIndex a t)
    val2 d<a ∧ ∃ j : ℤ, d=2^(val2 d)*(2*j+1) := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
  have hn' := (mem_erase.mp hn).1
  have idx : nodeIndex a (point (2^a) n) = n := by
    simp only [nodeIndex,point,Int.floor_intCast,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel,Int.toNat_natCast]
  dsimp only
  rw [idx]
  let d := signedNode (2^a) n
  have dne : d≠0 := by dsimp [d,signedNode]; exact sub_ne_zero.mpr (by exact_mod_cast hn')
  have val : (padicValRat 2 (point (2^a) n)).toNat = val2 d := by
    change (padicValRat 2 (d:ℚ)).toNat = _
    rw [padicValRat.of_int]
    simp [val2,padicValInt,Nat.factorization_def _ Nat.prime_two]
  unfold taper at positive
  rw [val] at positive
  obtain ⟨j,hj⟩ := odd_oddPart dne
  exact ⟨by change val2 d < a; by_contra! h; simp [Nat.sub_eq_zero_of_le (by omega : u≤val2 d)] at positive,
    j,by change d = _; conv_lhs => rw [eq_pow_mul_oddPart d,hj]⟩

/-- Existence of an active plan on raw incidence data. No layout, successful
execution, or input contraction is supplied. The numeric hypotheses are the
packing, scheduling, and field-capacity checks at this call. -/
noncomputable def buildActive {ell : ℕ} (f : ℤ[X]) (monic : f.Monic) (deg : 0<f.natDegree)
    (irr : Irreducible (f.map modTwo)) (e : ℕ) (degree : (f.map modTwo).degree=e)
    (hell : 0<ell) (T : Input (integralPolynomial f) ell) (hp : 0<T.p)
    (a u Δ : ℕ) (hu0 : 0<u) (hu : u≤a) (hum : u≤T.wires)
    (rows : ∀ v, (univ.filter fun x => T.graph.vertex x=v).card≤Δ)
    (cols : ∀ q, (univ.filter fun x => T.graph.packet x=q).card≤Δ)
    (large : 2*(Fintype.card (Fin a → Fin 64)^2)^2*Δ ≤ T.wires)
    (padded : 2^a*Fintype.card (Fin a → Fin 64)^2 ≤ T.wires)
    (capacity : T.wires*(2^(a+1)-1)+1≤2^e) :
    Active T := by
  classical
  let graph := TensorGraph.mk T.graph.vertex T.graph.packet
  let packed := admissible_packets graph a Δ rows cols large padded
  let rowsLabel := packed.choose
  let colsLabel := packed.choose_spec.choose
  let h := packed.choose_spec.choose_spec.choose
  let addr := packed.choose_spec.choose_spec.choose_spec.choose
  let spec := packed.choose_spec.choose_spec.choose_spec.choose_spec
  have inj := spec.1
  have hload := spec.2.1
  have hpack := spec.2.2.1
  have hor := spec.2.2.2
  let labels := Sum.elim rowsLabel colsLabel
  let cnt := T.wires*(2^(a+1)-1)+1
  let index := fun t => val2 (signedNode (2^a) (nodeIndex a t))
  let layout (t : ℚ) (ht : t ∈ grid (a+1) (2^a)) (ha : 0<taper u (height T.wires u) t) :
      NodeLayout T.graph (Fin 64) a (nodeIndex a t) (nodePrecision T.wires a u T.p t)
        (fun x => (addr x).1) (fun x => (addr x).2) :=
    let hi := active_coordinate a u _ t ht ha hu
    let ix : Fin a := ⟨index t, hi.1⟩
    let p := nodePrecision T.wires a u T.p t
    { groups := fun v => labels v ix
      i := index t
      active := hi.1
      oddNode := hi.2
      orientation := fun r c hk hn => hor r c ix hk hn
      weight := a+1-index t
      weightPositive := by have := hi.1; dsimp [index] at *; omega
      weightBound := le_rfl
      points := workingGrid f e ell p cnt
      unitDifferences := workingGrid_units f e ell p cnt capacity irr degree
      capacity := by rw [workingGrid_length]; exact Nat.lt_succ_self _
      nontrivial := working_nontrivial f monic deg ell p hell (by dsimp [p,nodePrecision]; omega) }
  refine {
    a := a
    u := u
    positive := hu0
    depthBound := hu
    sizeBound := hum
    P := Key a h
    packet := fun x => (addr x).1
    slot := fun x => (addr x).2
    injective := inj
    labels := labels
    Hpad := h*2^a
    loadBound := hload
    inventory := key_inventory a h
    packing := hpack
    layout := layout
    groupLabel := ?_ }
  intros; rfl



theorem admissible_active {ell : ℕ} (f : ℤ[X]) (monic : f.Monic) (deg : 0<f.natDegree)
    (irr : Irreducible (f.map modTwo)) (e : ℕ) (degree : (f.map modTwo).degree=e)
    (hell : 0<ell) (T : Input (integralPolynomial f) ell) (hp : 0<T.p)
    (a u Δ : ℕ) (hu0 : 0<u) (hu : u≤a) (hum : u≤T.wires)
    (rows : ∀ v, (univ.filter fun x => T.graph.vertex x=v).card≤Δ)
    (cols : ∀ q, (univ.filter fun x => T.graph.packet x=q).card≤Δ)
    (large : 2*(Fintype.card (Fin a → Fin 64)^2)^2*Δ ≤ T.wires)
    (padded : 2^a*Fintype.card (Fin a → Fin 64)^2 ≤ T.wires)
    (capacity : T.wires*(2^(a+1)-1)+1≤2^e) :
    ∃ D : Active T, D.a=a ∧ D.u=u :=
  ⟨buildActive f monic deg irr e degree hell T hp a u Δ hu0 hu hum rows cols large padded capacity,rfl,rfl⟩

/-- A schedule requests an active call using numerical conditions on the
raw graph. Base calls require no packing, interpolation or mode data. -/
structure Request {ell : ℕ} {f : ℤ[X]} (T : Input (integralPolynomial f) ell) (e : ℕ) where
  a : ℕ
  u : ℕ
  degreeLimit : ℕ
  precision : 0<T.p
  positive : 0<u
  level : u≤a
  size : u≤T.wires
  rows : ∀ v, (univ.filter fun x => T.graph.vertex x=v).card≤degreeLimit
  columns : ∀ q, (univ.filter fun x => T.graph.packet x=q).card≤degreeLimit
  large : 2*(Fintype.card (Fin a → Fin 64)^2)^2*degreeLimit ≤ T.wires
  padded : 2^a*Fintype.card (Fin a → Fin 64)^2 ≤ T.wires
  capacity : T.wires*(2^(a+1)-1)+1≤2^e

noncomputable def compileRequest {ell e : ℕ} {f : ℤ[X]} (monic : f.Monic) (deg : 0<f.natDegree)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree=e) (hell : 0<ell)
    {T : Input (integralPolynomial f) ell} (D : Request T e) : Active T :=
  buildActive f monic deg irr e degree hell T D.precision D.a D.u D.degreeLimit
    D.positive D.level D.size D.rows D.columns D.large D.padded D.capacity

/-- All recursive levels of the formal contraction agree with the Boolean
wire sum. The caller supplies a numerical schedule and a defining polynomial.
Packet addresses and child-to-parent identities are derived internally. -/
theorem scheduled_contraction {ell e : ℕ} {f : ℤ[X]} (monic : f.Monic) (deg : 0<f.natDegree)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree=e) (hell : 0<ell)
    (schedule : (T : Input (integralPolynomial f) ell) → Option (Request T e))
    (T : Input (integralPolynomial f) ell) :
    run (monic.map _) (fun U => (schedule U).map (compileRequest monic deg irr degree hell)) T =
      reduceUV (reduceScalar T.p) (integralPolynomial f) ell T.graph.contract :=
  run_correct _ _ T

end ModeCount.Creation
