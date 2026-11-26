import ModeCount.SparseParityLift
import ModeCount.SparseIncidences
import Mathlib.RingTheory.AdjoinRoot

namespace ModeCount.SparseQueryValue
open Polynomial AdjoinRoot Finset SparseParityLift
open scoped Polynomial Classical
noncomputable section
def h : ℤ[X] := X^2-X

/-- Horner form of the successive quadratic remainders. Evaluating at
z = h(y) recovers the untagged product up to the terminal quotient. -/
def digits {A : Type*} [CommRing A] (y : A) (z : A) : ℕ → ℤ[X] → A
  | 0,_ => 0
  | n+1,q => (q %ₘ h).eval₂ (Int.castRingHom A) y + z*digits y z n (q /ₘ h)

private theorem digits_spec {A : Type*} [CommRing A] (y : A) (n : ℕ) (q : ℤ[X]) :
    ∃ tail : A, digits y (y*(y-1)) n q + (y*(y-1))^n*tail = q.eval₂ (Int.castRingHom A) y := by
  induction n generalizing q with
  | zero => exact ⟨q.eval₂ (Int.castRingHom A) y,by simp [digits]⟩
  | succ n ih =>
    obtain ⟨tail,eq⟩ := ih (q /ₘ h)
    refine ⟨tail,?_⟩
    have division :=  congrArg (Polynomial.eval₂RingHom (Int.castRingHom A) y) (modByMonic_add_div q h)
    simp only [map_add,map_mul,coe_eval₂RingHom,h,eval₂_sub,eval₂_pow,eval₂_X] at division
    rw [digits,pow_succ]
    unfold h at eq ⊢
    linear_combination (y*(y-1))*eq + division

def poly (p : ℕ) : ℤ[X] := indicator p X
abbrev Word (k : ℕ) := ZMod (2^(k+1))
abbrev Jet (k : ℕ) := AdjoinRoot (X^(k+1) : (Word k)[X])

private theorem even_product (y : ℤ) : 2*(y*(y-1)/2)=y*(y-1) := by
  rcases Int.even_or_odd y with ⟨b,hb⟩|⟨b,hb⟩
  · have eq : y*(y-1)=2*(b*(y-1)) := by rw [hb]; ring
    rw [eq]; omega
  · have eq : y*(y-1)=2*(y*b) := by rw [hb]; ring
    rw [eq]; omega

def wordMap (k : ℕ) : Jet k →+* Word k :=
  AdjoinRoot.lift (RingHom.id _) 2 (by
    simp only [eval₂_pow,eval₂_X]
    exact_mod_cast ZMod.natCast_self (2^(k+1)))

/-- Divide the guaranteed two from each quadratic factor before putting it in
the formal V slot. The word map restores these twos at final readback. -/
def factor (k : ℕ) (y : ℤ) : Jet k :=
  digits (y : Jet k) (AdjoinRoot.root _*(↑(y*(y-1)/2):Jet k)) (k+1) (poly (k+1))

private theorem map_digits {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (y z : A) (n : ℕ) (q : ℤ[X]) :
    g (digits y z n q)=digits (g y) (g z) n q := by
  induction n generalizing q with
  | zero => simp [digits]
  | succ n ih =>
    simp only [digits,map_add,map_mul,ih]
    congr 1
    rw [Polynomial.hom_eval₂, RingHom.ext_int (g.comp (Int.castRingHom A)) (Int.castRingHom B)]

theorem factor_read (k : ℕ) (y : ℤ) :
    wordMap k (factor k y) = if Even y then 1 else 0 := by
  let A := Word k
  have quad : (2:A)*(↑(y*(y-1)/2):A)=(y:A)*(y-1) := by
    simpa only [map_mul,map_sub,map_intCast,map_ofNat,map_one,Int.coe_castRingHom] using
      congrArg (Int.castRingHom A) (even_product y)
  have nilp : ((y:A)*(y-1))^(k+1)=0 := by
    rw [←quad,mul_pow,show (2:A)^(k+1)=0 by exact_mod_cast ZMod.natCast_self (2^(k+1)),zero_mul]
  obtain ⟨t,eq⟩ := digits_spec (y:A) (k+1) (poly (k+1))
  rw [nilp,zero_mul,add_zero] at eq
  unfold factor
  rw [map_digits,map_intCast,map_mul,map_intCast,show wordMap k (root _) = 2 from lift_root _,quad,eq]
  convert parity k y using 1
  simp [poly,indicator,binomialSum,Polynomial.eval₂_finsetSum,eval₂_mul]

/-- Restore the power of two on each Taylor coordinate, as in the producer's
ordinary coefficient arrays, by substituting 2V for V. -/
def storeMap (k : ℕ) : Jet k →+* Jet k := AdjoinRoot.lift (of _) (2*AdjoinRoot.root _) (by
  simp only [eval₂_pow,eval₂_X,mul_pow]
  rw [show (AdjoinRoot.root (X^(k+1) : (Word k)[X]))^(k+1)=0 by
    simpa only [map_pow,mk_X] using (mk_self (f:=(X^(k+1) : (Word k)[X])))]
  simp)

def storedFactor (k : ℕ) (y : ℤ) : Jet k :=
  digits (y : Jet k) (AdjoinRoot.root _*(↑(y*(y-1)):Jet k)) (k+1) (poly (k+1))

theorem factor_stored (k : ℕ) (y : ℤ) :
    storeMap k (factor k y)=storedFactor k y := by
  unfold factor storedFactor
  rw [map_digits,map_intCast,map_mul,map_intCast,show storeMap k (root _)=2*root _ from lift_root _]
  apply congrArg (fun z => digits (y:Jet k) z (k+1) (poly (k+1)))
  have eq := congrArg (Int.castRingHom (Jet k)) (even_product y)
  simp only [map_mul,map_ofNat,Int.coe_castRingHom] at eq
  rw [mul_comm 2,mul_assoc,eq,Int.cast_mul]

/-- The final read in _branch_count adds the jet coefficients. This is
evaluation at one of the unique degree-bounded representative. -/
def storedRead (k : ℕ) (x : Jet k) :=
  (modByMonicHom ((monic_X (R:=Word k)).pow (k+1)) x).eval 1

theorem stored_read (k : ℕ) (x : Jet k) : storedRead k (storeMap k x)=wordMap k x := by
  have : Fact (1<2^(k+1)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  let q := modByMonicHom ((monic_X (R:=Word k)).pow (k+1)) x
  have small : q.natDegree < k+1 := by
    obtain ⟨g,rfl⟩ := mk_surjective x
    change (modByMonicHom _ (mk _ g)).natDegree < _
    rw [modByMonicHom_mk]
    by_cases hz : g %ₘ (X^(k+1) : (Word k)[X])=0
    · simp [hz]
    · apply (natDegree_lt_iff_degree_lt hz).mpr
      simpa using degree_modByMonic_lt g ((monic_X (R:=Word k)).pow (k+1))
  let z : (Word k)[X] := C 2*X
  have degreeZ : z.natDegree ≤ 1 := by
    simpa [z] using (natDegree_mul_le (p:=C (2:Word k)) (q:=X))
  have short : (q.comp z).natDegree < k+1 :=
    natDegree_comp_le.trans_lt ((Nat.mul_le_mul_left _ degreeZ).trans_lt (by simpa using small))
  have deg : (q.comp z).degree < (X^(k+1) : (Word k)[X]).degree := by
    rw [degree_X_pow]
    exact (degree_le_natDegree.trans_lt (by exact_mod_cast short))
  have rep : mk _ q=x := mk_leftInverse _ _
  rw [←rep]
  have stored : storeMap k (mk _ q)=mk _ (q.comp z) := by
    rw [storeMap,lift_mk,comp,Polynomial.hom_eval₂]
    congr 1

  rw [stored,storedRead,modByMonicHom_mk,(modByMonic_eq_self_iff ((monic_X (R:=Word k)).pow _)).mpr deg,
    wordMap,lift_mk,eval₂_id,eval_comp]
  simp [z]

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Normalized monomials satisfied by an assignment, including the constant monomial. -/
def hits (ms : Finset (Finset V)) (x : Finset V) : ℤ := (ms.filter (· ⊆ x)).card

def models (ms : I → Finset (Finset V)) : Finset (Finset V) :=
  univ.filter fun x => ∀ i, Even (hits (ms i) x)

def scope (ms : Finset (Finset V)) := ms.biUnion id

omit [Fintype V] in
private theorem restrict_hits (ms : Finset (Finset V)) (x : Finset V) :
    hits ms (scope ms ∩ x) = hits ms x := by
  unfold hits
  congr 2
  ext t
  have localScope (inRow : t∈ms) : t ⊆ scope ms := subset_biUnion_of_mem id inRow
  simp only [mem_filter,subset_inter_iff]
  tauto

/-- Unindexed incidence-subset formula for a sparse system. Its integer readback
counts assignments to every declared variable, including unused ones. -/
def valueAt (k : ℕ) (ms : I → Finset (Finset V)) : Jet k :=
  ∑ c : I → Finset V, if ∀ i,c i ⊆ scope (ms i) then
      (2 : Jet k)^(Fintype.card V-(univ.biUnion c).card) *
        ∏ i,SparseIncidences.coefficient (fun x => factor k (hits (ms i) x)) (c i) else 0

theorem exact_count_at (k : ℕ) (ms : I → Finset (Finset V)) (enough : Fintype.card V ≤ k) :
    (wordMap _ (valueAt k ms)).val=(models ms).card := by
  have eq := SparseIncidences.common_sum (scope ∘ ms) (fun i x => factor k (hits (ms i) x))
  change (wordMap k _).val=_
  change _ = valueAt k ms at eq
  rw [←eq,map_sum]
  have each (x : Finset V) :
      wordMap k (∏ i,factor k (hits (ms i) ((scope ∘ ms) i ∩ x))) =
        if x∈models ms then 1 else 0 := by
    simp only [map_prod,Function.comp_apply,restrict_hits,factor_read,models,mem_filter,mem_univ,true_and]
    split_ifs with all
    · simp [all]
    · push Not at all
      obtain ⟨i,miss⟩ := all
      exact prod_eq_zero (mem_univ i) (if_neg miss)
  simp_rw [each]
  have sz : (models ms).card < 2^(k+1) := by
    have bound := card_le_univ (models ms)
    rw [Fintype.card_finset] at bound
    exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le enough))
  rw [←sum_filter]
  simp [ZMod.val_natCast,Nat.mod_eq_of_lt sz]

abbrev value (ms : I → Finset (Finset V)) := valueAt (Fintype.card V) ms

theorem exact_count (ms : I → Finset (Finset V)) :
    (wordMap _ (value ms)).val=(models ms).card := exact_count_at _ _ le_rfl

/-- Same sum with the ordinary h(y)^j coefficients in the V slots. -/
def storedValueAt (k : ℕ) (ms : I → Finset (Finset V)) : Jet k :=
  ∑ c : I → Finset V, if ∀ i,c i ⊆ scope (ms i) then
      (2 : Jet k)^(Fintype.card V-(univ.biUnion c).card) *
        ∏ i,SparseIncidences.coefficient (fun x => storedFactor k (hits (ms i) x)) (c i) else 0

theorem stored_exact_count_at (k : ℕ) (ms : I → Finset (Finset V)) (enough : Fintype.card V ≤ k) :
    (storedRead _ (storedValueAt k ms)).val=(models ms).card := by
  have eq : storeMap k (valueAt k ms)=storedValueAt k ms := by
    simp [valueAt,storedValueAt,SparseIncidences.coefficient,map_sum,map_prod,apply_ite,map_ofNat,factor_stored]
  rw [←eq,stored_read,exact_count_at k ms enough]

abbrev storedValue (ms : I → Finset (Finset V)) := storedValueAt (Fintype.card V) ms

theorem stored_exact_count (ms : I → Finset (Finset V)) :
    (storedRead _ (storedValue ms)).val=(models ms).card := stored_exact_count_at _ _ le_rfl

end
end ModeCount.SparseQueryValue
