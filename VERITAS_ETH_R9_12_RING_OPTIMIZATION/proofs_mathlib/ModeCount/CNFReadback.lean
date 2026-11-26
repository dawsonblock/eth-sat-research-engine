import ModeCount.CNFChain
import ModeCount.SourceAdmission

namespace ModeCount.CNFChain
open SourceCNF Creation Hermite Polynomial AdjoinRoot Finset
open scoped Classical Polynomial

noncomputable section

private theorem constant_rep {A : Type*} [CommRing A] [Nontrivial A] {q : A[X]}
    (hq : q.Monic) (pos : 0 < q.natDegree) (k : ℕ) :
    modByMonicHom hq (k : AdjoinRoot q) = C (k : A) := by
  rw [←map_natCast (of q) k]
  change modByMonicHom hq (mk q (C (k:A))) = _
  rw [modByMonicHom_mk]
  apply (modByMonic_eq_self_iff hq).mpr
  exact degree_C_le.trans_lt (by rw [degree_eq_natDegree hq.ne_zero]; exact_mod_cast pos)

theorem base_coordinate {F : twoIntegral[X]} (hf : F.Monic) (pos : 0 < F.natDegree) (k : ℕ) :
    coordinate (ell:=1) hf (k : RingUV F 1) 0 0 = k := by
  letI : Nontrivial (AdjoinRoot F) := (nontrivial_iff_of_monic hf).mpr (by
    rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast pos)
  unfold coordinate
  rw [constant_rep _ (by simp) k,coeff_C_zero,constant_rep hf pos k,coeff_C_zero]

theorem word_of_nat (p k : ℕ) (bound : k < 2^p) :
    (canonicalWord p (reduceScalar p (k : twoIntegral))).val=k := by
  have bounded : (k : ZMod (2^p)).val=k := by simp [ZMod.val_natCast,Nat.mod_eq_of_lt bound]
  rw [←bounded,canonicalWord_read]

/-- For any encoded layout, read the constant coordinate of the recursive
result at the root precision using the same wire equality as the root input. -/
private theorem read_layout {E R C : Type} [Fintype E] [Fintype R] [Fintype C] [dec : DecidableEq E]
    (G : Layout E R C) {f : ℤ[X]} (mf : f.Monic) (pos : 0 < f.natDegree) (p : ℕ)
    (plan : (T : Input (integralPolynomial f) 1) → Option (Active T)) :
    let T := rootInput G f p
    let h := mf.map (Int.castRingHom twoIntegral)
    (canonicalWord p (coordinate (h.map (reduceScalar p)) (run h plan T) 0 0)).val =
      (canonicalWord p (reduceScalar p ((network G).contract : twoIntegral))).val := by
  dsimp only
  rw [run_correct]
  dsimp only [Input.direct,rootInput]
  have castEq := @cast_contract E R C G (RingUV (integralPolynomial f) 1) _
    _ (fun x y : E => Classical.propDecidable (x=y)) _ _
  rw [castEq,reduce_coordinate (reduceScalar p) (mf.map (Int.castRingHom twoIntegral)) 1,
    base_coordinate (mf.map (Int.castRingHom twoIntegral))
    (by rw [mf.natDegree_map]; exact pos)]
  congr 3
  rw [Subsingleton.elim (fun x y : E => Classical.propDecidable (x=y)) dec]

variable {n : ℕ} {C : Type} [Fintype C] (uses : Fin n → ℕ)
    (cl : Port uses → C) (positive : Port uses → Bool)
    {f : ℤ[X]} (s K : ℕ) (mf : f.Monic) (pos : 0 < f.natDegree)
    (irr : Irreducible (f.map modTwo)) (degree : (f.map modTwo).degree = ↑(4*(s-1).size : ℕ))
    (number : (T : Input (integralPolynomial f) 1) → Numbering T) (strong : Bool)

/-- Both direct and recursive routes return a working-ring value. Read its
actual (V^0,U^0) coefficient before restoring declared unused variables. -/
def routedWord : ℕ :=
  let lam := (s-1).size
  let prec := n+1
  let T := rootInput (layout uses cl positive) f prec
  let value := run (mf.map _) (fun U => if (Admission.decision K s lam).1 then
    (sourceRequest s lam U).map (compilePacked mf pos irr degree (by decide) (number U) strong)
    else none) T
  let monic := (mf.map (Int.castRingHom twoIntegral)).map (reduceScalar prec)
  (canonicalWord prec (coordinate monic value 0 0)).val

theorem routedWord_value :
    routedWord uses cl positive s K mf pos irr degree number strong =
      (canonicalWord (n+1) (reduceScalar (n+1) ((network (layout uses cl positive)).contract : twoIntegral))).val :=
  read_layout _ mf pos _ _

theorem routed_integer_count :
    recover (routedWord uses cl positive s K mf pos irr degree number strong)
      (Fintype.card (Unused uses)) (n+1) = Nat.card {x : Fin n → Bool // satisfies uses cl positive x} := by
  classical
  let G := layout uses cl positive
  let h := mf.map (Int.castRingHom twoIntegral)
  let cnt := (network G).contract
  have total : Fintype.card (Used uses) + Fintype.card (Unused uses)=n := by
    simpa using Fintype.card_congr (splitVars uses)
  have bound : cnt ≤ 2^(Fintype.card (Used uses)) := by
    dsimp only [cnt]
    rw [contract_eq_models]
    letI := Fintype.ofEquiv (Used uses) (names uses cl positive).symm
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp only [Fintype.card_fun,Fintype.card_bool]; rw [Fintype.card_congr (show Component G ≃ Used uses from names uses cl positive)])
  have small : cnt < 2^(n+1) := lt_of_le_of_lt bound
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have read : routedWord uses cl positive s K mf pos irr degree number strong = cnt := by
    unfold routedWord
    dsimp only
    exact (read_layout G mf pos (n+1) _).trans (word_of_nat _ _ small)
  rw [read,←Nat.mod_eq_of_lt small]
  exact integer_count uses cl positive

end
end ModeCount.CNFChain
