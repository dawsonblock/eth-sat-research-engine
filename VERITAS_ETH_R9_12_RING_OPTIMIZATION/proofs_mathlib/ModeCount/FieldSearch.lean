import ModeCount.CNFField
import ModeCount.PacketAddress
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace ModeCount.FieldSearch
open Polynomial Creation
open scoped Polynomial Classical
noncomputable section
abbrev F := ZMod 2
def frob (k : ℕ) : F[X] := X ^ (Nat.card F)^k - X

/-- The final Frobenius equality and all proper-divisor gcd checks. -/
def passes (f : F[X]) (d : ℕ) :=
  f ∣ frob d ∧ ∀ k, 0<k → k<d → k ∣ d → IsCoprime f (frob k)

theorem criterion (f : F[X]) (d : ℕ) (nd : f.natDegree=d) (pos : 0<d) :
    passes f d ↔ Irreducible f := by
  constructor
  · rintro ⟨full,guards⟩
    obtain ⟨g,ig,div⟩ := exists_irreducible_of_natDegree_pos (nd ▸ pos : 0<f.natDegree)
    have divides := ig.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (div.trans full)
    have lower := ig.natDegree_pos
    have le := Nat.le_of_dvd pos divides
    have same : g.natDegree=d := by
      by_contra ne
      have cop := guards _ lower (by omega) divides
      exact ig.not_isUnit (cop.isUnit_of_dvd' div (ig.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl g.natDegree)))
    obtain ⟨h,fac⟩ := div
    have fnz : f≠0 := by intro h; simp [h] at nd; omega
    have hnz : h≠0 := by rintro rfl; simp [fac] at fnz
    have dh : h.natDegree=0 := by rw [fac,natDegree_mul ig.ne_zero hnz,same] at nd; omega
    have unit : IsUnit h := isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hnz,dh]; rfl)
    exact fac ▸ (associated_mul_unit_left _ _ unit).irreducible_iff.mpr ig
  · intro ir
    refine ⟨ir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (nd ▸ dvd_rfl),?_⟩
    intro k hk small _
    apply ir.coprime_iff_not_dvd.mpr
    intro divides
    have := Nat.le_of_dvd hk (ir.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X divides)
    omega

def candidate (d low : ℕ) : ℤ[X] :=
  X^d + ofFn d (fun i => if low.testBit i.val then (1:ℤ) else 0)

theorem monic (d low : ℕ) : (candidate d low).Monic := monic_X_pow_add (ofFn_degree_lt _)
theorem degree (d low : ℕ) : (candidate d low).natDegree=d := by
  unfold candidate
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using ofFn_degree_lt (fun i : Fin d =>
    if low.testBit i.val then (1:ℤ) else 0)),natDegree_X_pow]

def lows (d : ℕ) := List.range' 1 (2^(d-1)) 2

private theorem covers (q : F[X]) (hm : q.Monic) (ir : Irreducible q) (d : ℕ) (nd : q.natDegree=d)
    (hd : 1<d) : ∃ low∈lows d,(candidate d low).map modTwo=q := by
  let w := (PacketAddress.bits d).symm (fun i => decide (q.coeff i.val ≠ 0))
  have bit (i : Fin d) : w.val.testBit i.val=decide (q.coeff i.val ≠ 0) :=
    congrFun ((PacketAddress.bits d).apply_symm_apply _) i
  have constant : q.coeff 0 ≠ 0 := by
    intro zero
    have dv := X_dvd_iff.mpr zero
    have eq := degree_eq_degree_of_associated (irreducible_X.associated_of_dvd ir dv)
    rw [degree_X,degree_eq_natDegree ir.ne_zero,nd] at eq
    exact (show (1:WithBot ℕ) ≠ ↑d by exact_mod_cast hd.ne) eq
  have odd := bit ⟨0,by omega⟩
  simp [constant] at odd
  refine ⟨w.val,List.mem_range'.mpr ⟨w.val/2,?_,?_⟩,?_⟩
  · have bound := w.isLt
    have powEq : 2^d=2^(d-1)*2 := by conv_lhs => rw [show d=d-1+1 by omega,pow_succ]
    have bound' := Nat.lt_of_lt_of_eq bound powEq
    omega
  · omega
  · ext j
    rw [coeff_map]
    by_cases lt : j<d
    · have b := bit ⟨j,lt⟩
      simp only [candidate,coeff_add,coeff_X_pow,if_neg (by omega : j≠d),zero_add,ofFn_coeff_eq_val_of_lt _ lt]
      have binary (x : F) : x=0 ∨ x=1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
      change w.val.testBit j = decide (q.coeff j ≠ 0) at b
      rcases binary (q.coeff j) with e|e <;> simp [e] at b <;> simp [b,e,modTwo]
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt lt) with rfl|gt
      · rw [show q.coeff d=1 by simpa only [nd] using hm.coeff_natDegree]
        simp [candidate,ofFn_coeff_eq_zero_of_ge]
      · rw [coeff_eq_zero_of_natDegree_lt (p:=q) (by omega),
          coeff_eq_zero_of_natDegree_lt (p:=candidate d w.val) (by rw [degree]; exact gt),map_zero]

def search (d : ℕ) := (lows d).find? fun low => decide (passes ((candidate d low).map modTwo) d)

theorem found (s : ℕ) (hs : 2 ≤ s) :
    ∃ low, search (4*(s-1).size)=some low := by
  let d := 4*(s-1).size
  have hsz : 0<(s-1).size := Nat.size_pos.mpr (by omega)
  have hd : 1<d := by dsimp [d]; omega
  obtain ⟨data⟩ := CNFField.available s hs
  have nd : (data.poly.map modTwo).natDegree=d := by
    have eq := data.degree
    rw [degree_eq_natDegree data.irreducible.ne_zero] at eq
    exact_mod_cast eq
  obtain ⟨low,mem,h⟩ := covers _ (data.monic.map _) data.irreducible d nd hd
  cases eq : search d with
  | some l => exact ⟨l,rfl⟩
  | none =>
    have miss := List.find?_eq_none.mp eq low mem
    simp [h,(criterion _ d nd (by omega)).mpr data.irreducible] at miss

theorem selected (d low : ℕ) (pos : 0<d) (h : search d=some low) :
    Irreducible ((candidate d low).map modTwo) := by
  exact (criterion _ _ (by rw [(monic d low).natDegree_map,degree]) pos).mp
    (of_decide_eq_true (List.find?_some (p:=fun l => decide (passes ((candidate d l).map modTwo) d)) h))

/-- Size of the entire candidate interval at the prescribed field degree. -/
theorem candidates_bound (s : ℕ) (hs : 2 ≤ s) : (lows (4*(s-1).size)).length ≤ (2*s)^4 := by
  have lam : 0<(s-1).size := Nat.size_pos.mpr (by omega)
  have lo := Nat.lt_size.mp (show (s-1).size-1<(s-1).size by omega)
  have top : 2^(s-1).size ≤ 2*s := by
    calc
      _ = 2^((s-1).size-1+1) := by congr 1; omega
      _ ≤ _ := by rw [pow_succ]; omega
  simp only [lows,List.length_range']
  apply (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ 1)).trans
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left top 4

end
end ModeCount.FieldSearch
