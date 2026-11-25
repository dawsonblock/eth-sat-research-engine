import ModeCount.ReachableSchedule
import ModeCount.PackingSchedule

namespace ModeCount.Creation
open Finset Polynomial Hermite Packet
open scoped Classical Polynomial

def leafLimit (s lam : ℕ) := (s+lam.sqrt-1)/lam.sqrt

private theorem active_size {s lam M : ℕ} (ha : leafLimit s lam < M) (hr : 0<lam.sqrt) :
    s ≤ M*lam.sqrt := by
  have := (Nat.div_lt_iff_lt_mul hr).mp ha
  omega

private theorem class_count (a : ℕ) :
    Fintype.card (Fin a → Fin 64)^2 = 2^(12*a) := by
  simp only [Fintype.card_fun,Fintype.card_fin]
  rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_mul]
  congr 1; ring

/-- A total policy: the parameters and degree cap at every active level are
prescribed. The direct fallback remains defined outside the large-size regime. -/
noncomputable def sourceRequest {f : ℤ[X]} {ell : ℕ} (s lam : ℕ)
    (T : Input (integralPolynomial f) ell) : Option (Request T (4*lam)) :=
  if h : leafLimit s lam<T.wires ∧ ∃ D : Request T (4*lam),
    D.a=aSched lam T.depth ∧ D.u=uSched lam T.depth ∧ D.degreeLimit=degreeLimit s then
    some h.2.choose else none

theorem source_leaf {f : ℤ[X]} {ell s lam : ℕ} (T : Input (integralPolynomial f) ell)
    (leaf : T.wires ≤ leafLimit s lam) : sourceRequest s lam T=none := by
  simp [sourceRequest,not_lt.mpr leaf]

/-- The fixed policy cannot fall back to a direct sum at any sufficiently large
reachable active size whose graph satisfies the degree limit. -/
theorem source_activates (C : ℕ) :
    ∃ limit, ∀ lam ≥ limit, ∀ {f : ℤ[X]} {ell s : ℕ} {T : Input (integralPolynomial f) ell},
    2^(lam-1) ≤ s → s ≤ 2^lam → Reachable C s lam T → leafLimit s lam<T.wires →
    (∀ r,(univ.filter fun e => T.graph.vertex e=r).card≤degreeLimit s) →
    (∀ c,(univ.filter fun e => T.graph.packet e=c).card≤degreeLimit s) →
    ∃ D, sourceRequest s lam T=some D ∧ D.a=aSched lam T.depth ∧
      D.u=uSched lam T.depth ∧ D.degreeLimit=degreeLimit s := by
  obtain ⟨cap,packing⟩ := eventually_packing_schedule C
  obtain ⟨wide,width⟩ := schedule_bound C
  refine ⟨max 1 (max cap wide),?_⟩
  intro lam hl f ell s T lo hi reach active rows cols
  have hl1 : 1≤lam := by omega
  have hr : 0<lam.sqrt := by exact Nat.sqrt_pos.mpr hl1
  have hs : 0<s := (Nat.two_pow_pos _).trans_le lo
  obtain ⟨hm,hp,_⟩ := reachable_bounds reach
  have old := (Nat.le_mul_of_pos_right T.wires (by positivity : 0<8^T.depth)).trans hm
  have low := active_size active hr
  have hd := depth_bound hs hm low (show lam.sqrt^2≤lam by simpa [pow_two] using Nat.sqrt_le lam)
  obtain ⟨hu,_⟩ := width lam (by omega) T.depth hd
  obtain ⟨h1,h2,_,h4,h5⟩ := packing lam (by omega) T.depth s T.wires lo hi low old
  let D : Request T (4*lam) := {
    a := aSched lam T.depth
    u := uSched lam T.depth
    degreeLimit := degreeLimit s
    precision := hp
    positive := hu
    level := by unfold aSched; omega
    size := h5
    rows := rows
    columns := cols
    large := by simpa only [class_count] using h1
    padded := by simpa only [class_count] using h2
    capacity := by simpa only [pow_succ',Nat.mul_comm 2 (2^_)] using h4 }
  have h : leafLimit s lam<T.wires ∧ ∃ A : Request T (4*lam), A.a=aSched lam T.depth ∧
      A.u=uSched lam T.depth ∧ A.degreeLimit=degreeLimit s := ⟨active,D,rfl,rfl,rfl⟩
  exact ⟨h.2.choose,by simp only [sourceRequest,dif_pos h],h.2.choose_spec⟩

/-- The supplied policy argument in scheduled_contraction is now instantiated. -/
theorem prescribed_contraction {ell lam : ℕ} {f : ℤ[X]} (s : ℕ)
    (mf : f.Monic) (positive : 0<f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree=4*lam) (hell : 0<ell)
    (T : Input (integralPolynomial f) ell) :
    run (mf.map _) (fun U => (sourceRequest s lam U).map
      (compileRequest mf positive irr degree hell)) T =
      reduceUV (reduceScalar T.p) (integralPolynomial f) ell T.graph.contract :=
  scheduled_contraction mf positive irr degree hell (sourceRequest s lam) T

end ModeCount.Creation
