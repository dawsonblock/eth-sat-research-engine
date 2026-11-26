import ModeCount.NativeLeaf
import Mathlib.Algebra.Polynomial.OfFn

namespace ModeCount.NativeCoordinates
open NativeJet NativeProduct Polynomial AdjoinRoot Creation Finset
open scoped Classical Polynomial
noncomputable section

private theorem defining_lower (p e count : ℕ) (tap : ℕ → ℕ) (ht : ∀ j < count,tap j < e) :
    (∑ j ∈ range count, (X : (ZMod (2^p))[X])^(tap j)).degree < e := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  rw [finsetSum_coeff]
  exact sum_eq_zero fun j hj => by simp [coeff_X_pow,(ne_of_lt ((ht j (mem_range.mp hj)).trans_le hn)).symm]

theorem monic (p e count : ℕ) (tap : ℕ → ℕ) (ht : ∀ j < count,tap j < e) :
    (defining p e count tap).Monic := monic_X_pow_add (defining_lower _ _ _ _ ht)

private theorem extract {A : Type*} [CommRing A] [Nontrivial A] {F : A[X]} (hf : F.Monic)
    (n : ℕ) (hd : F.degree=n) (a : ℕ → A) (i : Fin n) :
    (modByMonicHom hf (value (of F) (root F) n a)).coeff i.val = a i.val := by
  let q := Polynomial.ofFn n (fun j => a j.val)
  have packed : value (of F) (root F) n a = mk F q := by
    unfold value q
    rw [ofFn_eq_sum_monomial,map_sum,Finset.sum_range]
    apply sum_congr rfl
    intro j _
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,mk_X]
    rfl
  rw [packed,modByMonicHom_mk,(modByMonic_eq_self_iff hf).mpr (by rw [hd]; exact ofFn_degree_lt _)]
  exact ofFn_coeff_eq_val_of_lt _ i.isLt

/-- Decoding an array and reading its monic representatives returns every input
word modulo the precision, including high extension coordinates. -/
theorem read_coordinate (p e count ell : ℕ) (tap : ℕ → ℕ) (ht : ∀ j < count,tap j < e)
    (hp : 0<p) (he : 0<e) (a : Array2) (v : Fin ell) (u : Fin e) :
    coordinate (monic p e count tap ht) (readJet p e count ell tap a) v.val u.val =
      (a v u : ZMod (2^p)) := by
  have : Fact (1<2^p) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  let F := defining p e count tap
  have hd : F.degree=e := by
    change (X^e+_ : (ZMod (2^p))[X]).degree=e
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; apply defining_lower _ _ _ _ ht),degree_X_pow]
  have : Nontrivial (AdjoinRoot F) := (nontrivial_iff_of_monic (monic p e count tap ht)).mpr (by rw [hd]; exact_mod_cast he)
  unfold coordinate readJet
  rw [extract _ ell (degree_X_pow ell) _ v]
  change (modByMonicHom _ (value (of F) (root F) e (fun j => (a v j : ZMod (2^p))))).coeff u.val=_
  exact extract _ e hd _ u

def Canonical (p e ell : ℕ) (a : Array2) :=
  ∀ i < ell, ∀ j < e, 0 ≤ a i j ∧ a i j < ((2^p:ℕ):ℤ)

theorem unique_words (p e count ell : ℕ) (tap : ℕ → ℕ) (ht : ∀ j < count,tap j < e)
    (hp : 0<p) (he : 0<e) (a b : Array2) (ha : Canonical p e ell a) (hb : Canonical p e ell b)
    (same : readJet p e count ell tap a=readJet p e count ell tap b) :
    ∀ i : Fin ell, ∀ j : Fin e, a i j = b i j := by
  intro i j
  have eq := congrArg (fun z => coordinate (monic p e count tap ht) z i.val j.val) same
  rw [read_coordinate _ _ _ _ _ ht hp he _ i j,read_coordinate _ _ _ _ _ ht hp he _ i j] at eq
  have toWord (z : ℤ) (hz : 0≤z ∧ z<((2^p:ℕ):ℤ)) : ((z : ZMod (2^p)).val : ℤ)=z := by
    rw [ZMod.val_intCast,Int.emod_eq_of_lt hz.1 hz.2]
  exact (toWord _ (ha i i.isLt j j.isLt)).symm.trans
    ((congrArg (fun z : ZMod (2^p) => (z.val:ℤ)) eq).trans (toWord _ (hb i i.isLt j j.isLt)))

private theorem mask_range (p : ℕ) (a : ℤ) : 0≤wideMask p a ∧ wideMask p a < ((2^p:ℕ):ℤ) :=
  ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

theorem leaf_canonical {E V Q : Type*} [Fintype E] [Fintype V] [Fintype Q]
    (H : Packet.ChildNetwork E V Q Array2) (wire : E ≃ Fin (Fintype.card E))
    (vertex : Fin (Fintype.card (V ⊕ Q)) ≃ (V ⊕ Q)) (p f e ell : ℕ) :
    Canonical p e ell (NativeJet.direct H wire vertex p f e ell) := by
  have all (n : ℕ) (entry : Fin n → Array2) :
      Canonical p e ell (foldEntries (jetAdd p) (fun _ _ => 0) n entry) := by
    cases n with
    | zero => intro i hi j hj; exact ⟨by rfl,by dsimp [foldEntries]; positivity⟩
    | succ n => intro i hi j hj; exact mask_range _ _
  exact all _ _

private theorem live_tap (f e : ℕ) (j : ℕ) (hj : j<(taps f e).length) : index f e j < e := by
  have mem := List.getElem_mem (l:=taps f e) (n:=j) hj
  simpa [index,List.getElem?_eq_getElem hj] using List.mem_range.mp (List.mem_filter.mp mem).1

/-- Each integer returned by the leaf evaluator equals the canonical coordinate
of the independent direct contraction on the interpreted input tables. -/
theorem leaf_word {E V Q : Type*} [Fintype E] [Fintype V] [Fintype Q] [DecidableEq E]
    (H : Packet.ChildNetwork E V Q Array2) (wire : E ≃ Fin (Fintype.card E))
    (vertex : Fin (Fintype.card (V ⊕ Q)) ≃ (V ⊕ Q)) (p f e ell : ℕ)
    (hp : 0<p) (he : 0<e) (hell : 0<ell) (v : Fin ell) (u : Fin e) :
    let count := (taps f e).length
    let tap := index f e
    NativeJet.direct H wire vertex p f e ell v u =
      ((coordinate (monic p e count tap (live_tap f e))
        (mapNetwork H (readJet p e count ell tap)).contract v.val u.val).val : ℤ) := by
  dsimp only
  let out := NativeJet.direct H wire vertex p f e ell
  let rd := readJet p e (taps f e).length ell (index f e)
  have equal : rd out=(mapNetwork H rd).contract := native_leaf H wire vertex p f e ell he hell (RingHom.id _)
  rw [←equal,read_coordinate _ _ _ _ _ (live_tap f e) hp he out v u,ZMod.val_intCast]
  have canon := leaf_canonical H wire vertex p f e ell v v.isLt u u.isLt
  exact (Int.emod_eq_of_lt canon.1 canon.2).symm

end
end ModeCount.NativeCoordinates
