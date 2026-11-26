import ModeCount.FixedDensityProgram
import ModeCount.ResultLoopExpressions

namespace ModeCount.BaseRoot
open Creation ReturnedNetwork ReturnedRecovery Hermite Polynomial AdjoinRoot Finset
open scoped Classical Polynomial
noncomputable section

abbrev Jet (A : Type*) [CommRing A] (ell : ℕ) := AdjoinRoot (X^ell : A[X])
def rep {A : Type*} [CommRing A] {ell : ℕ} (v : Jet A ell) :=
  modByMonicHom ((monic_X (R:=A)).pow ell) v

def mapJet {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (ell : ℕ) :
    Jet A ell →+* Jet B ell := AdjoinRoot.map g _ _ (by simp)

private theorem map_mk {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (ell : ℕ)
    (q : A[X]) : mapJet g ell (mk _ q) = mk _ (q.map g) := by
  rw [mapJet, AdjoinRoot.map, lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

theorem rep_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (ell : ℕ)
    (x : Jet A ell) : rep (mapJet g ell x) = (rep x).map g := by
  obtain ⟨q,rfl⟩ := mk_surjective x
  rw [map_mk,rep,modByMonicHom_mk,rep,modByMonicHom_mk]
  simpa using (Polynomial.map_modByMonic (p:=q) g ((monic_X (R:=A)).pow ell)).symm

/-- Pick an integer lift of each input coefficient before entering the recursion. -/
def liftJet {p ell : ℕ} (x : Jet (ZMod (2^p)) ell) : Jet ℤ ell :=
  mk _ (liftPoly (fun w : ZMod (2^p) => (w.val : ℤ)) (rep x))

theorem lift_section (p ell : ℕ) (x : Jet (ZMod (2^p)) ell) :
    mapJet (Int.castRingHom (ZMod (2^p))) ell (liftJet x) = x := by
  rw [liftJet,map_mk]
  unfold liftPoly Polynomial.sum
  simp only [Polynomial.map_sum,map_monomial,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [←Polynomial.sum, sum_monomial_eq]
  exact mk_leftInverse _ _

private theorem read_integer (p : ℕ) (a : ℤ) :
    canonicalWord p (reduceScalar p (a : twoIntegral)) = (a : ZMod (2^p)) := by
  let w : ZMod (2^p) := a
  have eq := zmod_represents p (w.val : ℤ) a 1 (by decide) (a : twoIntegral)
    (by simp) (by simp [w])
  rw [←eq]
  simpa using canonicalWord_read p w

private theorem extension_rep {F : twoIntegral[X]} (h : F.Monic) (hd : 0<F.natDegree)
    (z : ℤ) : modByMonicHom h (z : AdjoinRoot F) = C (z : twoIntegral) := by
  rw [←map_intCast (of F) z]
  change modByMonicHom h (mk F (C (z:twoIntegral)))=_
  rw [modByMonicHom_mk,(modByMonic_eq_self_iff h).mpr
    (degree_C_le.trans_lt (by rw [degree_eq_natDegree h.ne_zero]; exact_mod_cast hd))]

variable {R C' : Type} [Fintype R] [Fintype C'] [DecidableEq R] [DecidableEq C'] {m p ell : ℕ}

/-- One Boolean index per wire identity; each table receives bits in its declared port order. -/
def direct {A : Type*} [CommRing A] (N : Parent R C' m) (table : R ⊕ C' → List Bool → A) : A :=
  ∑ x : Fin m → Bool, ∏ v, table v ((N.ports v).map x)

omit [DecidableEq R] [DecidableEq C'] in
private theorem direct_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (N : Parent R C' m) (t : R ⊕ C' → List Bool → A) :
    direct N (fun v b => g (t v b)) = g (direct N t) := by simp [direct,map_sum,map_prod]

/-- Contract once in the extension and return a reader for its base-ring coordinates. -/
def word (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) : ℕ → ℕ → ZMod (2^p) :=
  let f := FieldControl.field s hs
  let F := integralPolynomial f.poly
  let embed := mapJet (Int.castRingHom (AdjoinRoot F)) ell
  let value := OrderedRoot.contract (p:=p) N (fun a b => embed (liftJet (t a b))) s K
    f.monic f.positive f.irreducible f.degree hell Numbering.ofFinite strong wires
  fun v u => canonicalWord p (coordinate ((f.monic.map (Int.castRingHom twoIntegral)).map (reduceScalar p)) value v u)

theorem word_correct (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hp : 0<p) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) (v u : ℕ) :
    word N t s K hs hell wires strong v u = if u=0 then (rep (direct N t)).coeff v else 0 := by
  let f := FieldControl.field s hs
  let F := integralPolynomial f.poly
  let lifted := fun a b => liftJet (t a b)
  let scalar := Int.castRingHom (AdjoinRoot F)
  let embed := mapJet scalar ell
  let h := f.monic.map (Int.castRingHom twoIntegral)
  have pos : 0<F.natDegree := by change 0<(f.poly.map _).natDegree; rw [f.monic.natDegree_map]; exact f.positive
  have weight (x : Fin m → Bool) :
      ReturnedRecovery.weight N (fun a b => embed (lifted a b)) x x =
      ∏ a, embed (lifted a ((N.ports a).map x)) := by
    apply prod_congr rfl
    intro a _
    cases a <;> rfl
  unfold word
  rw [OrderedRoot.contract_correct (hp:=hp),reduce_coordinate _ h,Finset.sum_congr rfl (fun x _ => weight x)]
  change canonicalWord p (reduceScalar p (coordinate h (direct N (fun a b => embed (lifted a b))) v u)) = _
  rw [direct_map]
  change canonicalWord p (reduceScalar p ((modByMonicHom h ((rep (embed (direct N lifted))).coeff v)).coeff u))=_
  rw [rep_map,coeff_map]
  change canonicalWord p (reduceScalar p ((modByMonicHom h (↑((rep (direct N lifted)).coeff v) : AdjoinRoot F)).coeff u)) = _
  rw [extension_rep h pos,coeff_C]
  by_cases high : u≠0
  · simp [high,show canonicalWord p 0=0 from by simpa using canonicalWord_read p 0]
  have low : u=0 := by omega
  subst u
  simp only [ite_true]
  rw [read_integer]
  let red := Int.castRingHom (ZMod (2^p))
  have back : mapJet red ell (direct N lifted) = direct N t := by
    rw [←direct_map]
    simp [red,lifted,lift_section]
  rw [←back,rep_map,coeff_map]
  rfl

def run (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) (v : ℕ) :=
  word N t s K hs hell wires strong v 0

theorem coefficient_correct (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hp : 0<p) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) (v : ℕ) :
    run N t s K hs hell wires strong v = (rep (direct N t)).coeff v := by
  simpa [run] using word_correct N t s K hs hp hell wires strong v 0

/-- The actual shape of the canonical root integer tuple, including all extension coordinates. -/
def response (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) :=
  let read := word N t s K hs hell wires strong
  (List.range ell).map fun v => (List.range (4*(s-1).size)).map fun u => (read v u).val

abbrev outsideBase := ResultLoop.outsideBase

/-- The executor's post-contraction error branch is unreachable on the represented result. -/
theorem result_guard (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hp : 0<p) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) :
    outsideBase (response N t s K hs hell wires strong) = false := by
  have h := Nat.size_pos.mpr (show 0<s-1 by omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*(s-1).size ≠ 0 by omega)
  simp [outsideBase,ResultLoop.outsideBase,response,word_correct N t s K hs hp hell wires strong,hd,List.range_succ_eq_map]

/-- Assemble the returned coefficients into the original truncated ring. -/
def contract (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) :
    Jet (ZMod (2^p)) ell :=
  let coeff := run N t s K hs hell wires strong
  mk _ (Polynomial.ofFn ell (fun i => coeff i.val))

theorem exact_contraction (N : Parent R C' m) (t : R ⊕ C' → List Bool → Jet (ZMod (2^p)) ell)
    (s K : ℕ) (hs : 2 ≤ s) (hp : 0<p) (hell : 0<ell) (wires : m ≤ K*s) (strong : Bool) :
    contract N t s K hs hell wires strong = direct N t := by
  have : Fact (1 < 2^p) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  have small (x : Jet (ZMod (2^p)) ell) : (rep x).degree < ell := by
    obtain ⟨q,rfl⟩ := mk_surjective x
    rw [rep,modByMonicHom_mk]
    simpa using degree_modByMonic_lt q ((monic_X (R:=ZMod (2^p))).pow ell)
  unfold contract
  dsimp only
  have same : Polynomial.ofFn ell (fun i => run N t s K hs hell wires strong i.val) =
      rep (direct N t) := by
    ext i
    by_cases hi : i < ell
    · rw [ofFn_coeff_eq_val_of_lt _ hi]
      exact coefficient_correct N t s K hs hp hell wires strong i
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
      exact (coeff_eq_zero_of_degree_lt ((small _).trans_le (by exact_mod_cast Nat.le_of_not_gt hi))).symm
  rw [same]
  exact mk_leftInverse _ _

end
end ModeCount.BaseRoot
