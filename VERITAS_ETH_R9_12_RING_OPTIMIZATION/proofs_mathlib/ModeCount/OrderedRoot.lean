import ModeCount.ReturnedHermite
import ModeCount.SourceAdmission

set_option Elab.async false
namespace ModeCount.OrderedRoot
open Creation ReturnedNetwork ReturnedRecovery Hermite Polynomial Finset
open scoped Classical Polynomial

noncomputable section
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {m ell p : ℕ}
    (N : Parent R C m) {f : ℤ[X]} (tensor : R ⊕ C → List Bool → RingUV (integralPolynomial f) ell)
    (s K : ℕ)

/-- Direct-range branch, in vertex-tuple order and little-endian assignment order. -/
def leaf : Working (integralPolynomial f) ell p :=
  ∑ word : Fin (2^m), (N.vertices.map fun v =>
    reduceUV (reduceScalar p) (integralPolynomial f) ell
      (tensor v ((N.ports v).map (fun e => word.val.testBit e.val)))).prod

theorem leaf_correct : leaf (p:=p) N tensor =
    reduceUV (reduceScalar p) (integralPolynomial f) ell (∑ x, ReturnedRecovery.weight N tensor x x) := by
  have vs : N.vertices.toFinset=univ := by ext v; simp [N.all v]
  rw [leaf,map_sum]
  apply Fintype.sum_equiv (PacketAddress.bits m)
  intro word
  unfold ReturnedRecovery.weight
  rw [map_prod,←List.prod_toFinset _ N.unique,vs]
  apply prod_congr rfl
  intro v _
  cases v <;> rfl

/-- A successful root preflight implies the active multiplicity and grid capacity
for the actual root, even when the declared wire upper bound is larger. -/
theorem admitted_parameters (wires : m≤K*s) (go : (Admission.decision K s (s-1).size).1=true)
    (active : leafLimit s (s-1).size < m) :
    let lam := (s-1).size
    let a := aSched lam 0
    let u := uSched lam 0
    0 < u ∧ u ≤ a ∧ u ≤ m ∧ m*(2^(a+1)-1)+1 ≤ 2^(4*lam) := by
  dsimp only
  have scan := (Admission.scan_iff _ _ _ _).mp go 0
  have chk := scan (by simpa [PythonPreflight.root] using active.trans_le wires)
  simp only [PythonPreflight.start,Nat.zero_add,pow_zero,Nat.div_one,PythonPreflight.root,
    Admission.checkLevel,Bool.and_eq_true,PythonPreflight.active,PythonPreflight.probe,
    PythonPreflight.fits,decide_eq_true_eq,one_mul,not_le,not_or,not_not,not_lt] at chk
  obtain ⟨⟨_,⟨⟨positive,level⟩,size⟩,_⟩,cap⟩ := chk
  refine ⟨positive,level,by omega,?_⟩
  rw [pow_succ']
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ wires) 1).trans cap

variable (mf : f.Monic) (pos : 0<f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree=↑(4*(s-1).size : ℕ)) (hell : 0<ell)
    (number : (U : Input (integralPolynomial f) ell) → Numbering U) (strong : Bool)

/-- Root dispatch with the manuscript schedule and the packed recursive policy.
The typed input represents the ordered, validated network after field selection. -/
def contract (N : Parent R C m)
    (tensor : R ⊕ C → List Bool → RingUV (integralPolynomial f) ell) (s K : ℕ)
    (mf : f.Monic) (pos : 0<f.natDegree) (irr : Irreducible (f.map modTwo))
    (degree : (f.map modTwo).degree=↑(4*(s-1).size : ℕ)) (hell : 0<ell)
    (number : (U : Input (integralPolynomial f) ell) → Numbering U) (strong : Bool)
    (wires : m≤K*s) : Working (integralPolynomial f) ell p := by
  let lamS := (s-1).size
  exact
    if h : (Admission.decision K s lamS).1=true ∧ leafLimit s lamS < m then
      let descendant := fun U : Input (integralPolynomial f) ell => (sourceRequest s lamS U).map
        (compilePacked mf pos irr degree hell (number U) strong)
      ReturnedHermite.recover (p:=p) N mf descendant tensor 0 (4*lamS) strong
        (admitted_parameters s K wires h.1 h.2).2.1
    else leaf N tensor

/-- Either dispatch branch returns the Boolean contraction of the ordered input. -/
theorem contract_correct (hp : 0<p) (wires : m≤K*s) :
    contract (p:=p) (N:=N) (tensor:=tensor) (s:=s) (K:=K) (mf:=mf) (pos:=pos)
      (irr:=irr) (degree:=degree) (hell:=hell) (number:=number) (strong:=strong) wires =
      reduceUV (reduceScalar p) (integralPolynomial f) ell (∑ x, ReturnedRecovery.weight N tensor x x) := by
  unfold contract
  dsimp only
  split
  · rename_i h
    obtain ⟨positive,_,size,capacity⟩ := admitted_parameters s K wires h.1 h.2
    apply ReturnedHermite.recovered_parent <;> assumption
  · exact leaf_correct N tensor

end
end ModeCount.OrderedRoot
