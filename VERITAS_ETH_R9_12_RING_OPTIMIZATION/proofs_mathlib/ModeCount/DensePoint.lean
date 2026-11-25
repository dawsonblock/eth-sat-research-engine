import ModeCount.NormalizedKernel
import ModeCount.PointChildren
import ModeCount.PointInterpolation

namespace ModeCount.Packet
open Finset Normalized
variable {R E G P : Type*} [CommRing R] [Fintype E] [DecidableEq E] [Fintype G]
    [DecidableEq G] [Fintype P] [DecidableEq P]
    {Rows Tiles : G → P → Type*} [∀ g k, Fintype (Rows g k)] [∀ g k, DecidableEq (Rows g k)]
    [∀ g k, Fintype (Tiles g k)] [∀ g k, DecidableEq (Tiles g k)]
    {Cols : ∀ g k, Tiles g k → Type*} [∀ g k l, Fintype (Cols g k l)]

/- A crossing tile contributes a source linear form for every retained
geometric exponent. Column occurrences can have repeated endpoints. -/
variable (label : E → G) (owner : ∀ g k, Tiles g k → G)
    (index : ∀ g k l, Cols g k l → ℤ)
    (readColumn : ∀ g k l, Cols g k l → Bits label (owner g k l) → R)
    (rowBit : ∀ g k, Rows g k → Bits label g → Bool)
    (localSum : ∀ g k, Rows g k → Bits label g → R)
    (old : ∀ g, Bits label g → R)
    (S : Finset ℤ) (K i p w : ℕ) (t : ℤ) (z invOdd : R)
    (offset : ∀ g k, Rows g k → Tiles g k → ℤ)

private def select (b : Bool) (x : R) : R := if b then x else 1-x
private def signed (b : Bool) (x : R) : R := if b then x else -x

abbrev TileModes (Tiles : G → P → Type*) (N : ℕ) (g : G) (k : P) := Tiles g k × Fin N

private noncomputable def mode (d : ℤ) (b : ℕ) :=
  value S K t d z invOdd * ((2:R)^(i+1-val2 (t-d)) * Ring.inverse (factor K t d z))^b

def densePoint : R :=
  ∑ x : E → Bool, ∏ g, old g (groupBits label x g) * ∏ k, ∏ r,
    select (rowBit g k r (groupBits label x g)) (localSum g k r (groupBits label x g) +
      ∑ l, ∑ c : Cols g k l,
        value S K t (offset g k r l + 2^(i+1)*index g k l c) z invOdd *
          readColumn g k l c (groupBits label x (owner g k l)))

/-- Local selector and signed crossing coefficients of one row. -/
noncomputable def rowTerm {T : Type*} (d : T → ℤ) (bit : Bool) (localValue : R) :
    Option (T × Fin (p-w)) → R
  | none => select bit localValue
  | some (l,b) => signed bit (mode S K i t z invOdd (d l) b.val)

noncomputable def tileEntry (g : G) (k : P) (y : Bits label g) (r : Rows g k) :
    Option (TileModes Tiles (p-w) g k) → R :=
  rowTerm S K i p w t z invOdd (offset g k r) (rowBit g k r y) (localSum g k r y)

def tileLinear {N : ℕ} (g : G) (k : P) (tag : TileModes Tiles N g k)
    (y : Bits label (owner g k tag.1)) :=
  ∑ c : Cols g k tag.1, (index g k tag.1 c : R)^tag.2.val * readColumn g k tag.1 c y

noncomputable def childSum : R :=
  let N := p-w
  let entries := tileEntry label rowBit localSum S K i p w t z invOdd offset
  let owners := fun g k (tag : TileModes Tiles N g k) => owner g k tag.1
  let forms := fun g k (tag : TileModes Tiles N g k) => tileLinear label owner index readColumn g k tag
  ∑ b ∈ univ.filter (fun b : Tuple Rows (TileModes Tiles N) p =>
    (∑ g, ∑ k, cost (fun tag => w+tag.2.val) (b g k)) < p),
    ∏ s, childValue label old entries owners forms p b s

/-- Direct dense normalized Cauchy evaluation equals the precision-filtered sum
of child contractions. Only tile geometry and ring precision are hypotheses. -/
theorem dense_point_children (hp : (2:R)^p = 0) (hi : i<K) (hw : w ≤ K-i)
    (geometry : ∀ g k r l, let d := offset g k r l
      t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧
        ∀ c, d + 2^(i+1)*index g k l c ∈ S) :
    densePoint label owner index readColumn rowBit localSum old S K i t z invOdd offset =
      childSum label owner index readColumn rowBit localSum old S K i p w t z invOdd offset := by
  classical
  unfold childSum
  dsimp only
  let N := p-w
  let entries := tileEntry label rowBit localSum S K i p w t z invOdd offset
  let owners := fun g k (tag : TileModes Tiles N g k) => owner g k tag.1
  let forms := fun g k (tag : TileModes Tiles N g k) => tileLinear label owner index readColumn g k tag
  trans affinePoint label old entries owners forms
  · apply sum_congr rfl
    intro x _
    apply prod_congr rfl
    intro g _
    congr 1
    apply prod_congr rfl
    intro k _
    apply prod_congr rfl
    intro r _
    let y := groupBits label x g
    have tile (l : Tiles g k) :
        (∑ c : Cols g k l, value S K t (offset g k r l+2^(i+1)*index g k l c) z invOdd *
          readColumn g k l c (groupBits label x (owner g k l))) =
        ∑ b : Fin N, mode S K i t z invOdd (offset g k r l) b.val *
          forms g k (l,b) (groupBits label x (owner g k l)) := by
      obtain ⟨hd,hv,hm,hcols⟩ := geometry g k r l
      have h (c : Cols g k l) := (crossing S K i p w t (offset g k r l) (index g k l c)
        z invOdd hp hi hw hd hv hm (hcols c)).2
      simp_rw [h, Finset.sum_mul]
      rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro b _
      simp [forms,tileLinear,mode,mul_sum,mul_assoc]
    simp_rw [tile]
    rw [← Fintype.sum_prod_type']
    cases hb : rowBit g k r (groupBits label x g) <;>
      simp [entries,tileEntry,rowTerm,select,signed,hb,owners,forms,tileLinear, Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc,add_comm] <;> rfl
  · apply point_children label old entries owners forms (2:R) p hp (fun _ _ tag => w+tag.2.val)
    intro g k y r tag
    obtain ⟨l,b⟩ := tag
    obtain ⟨hd,hv,hm,hcols⟩ := geometry g k r l
    -- At j=0 the restored target is the tile representative itself, including
    -- for empty tiles where there is no column to use as a witness.
    have hc := (crossing S K i p w t (offset g k r l) 0 z invOdd hp hi hw hd hv hm
      (by simpa using hm)).1 b.val
    have hadmit := (pow_dvd_pow (2:R) (show w+b.val ≤ K-i+b.val by omega)).trans hc
    cases hb : rowBit g k r y <;> simpa [entries,tileEntry,rowTerm,mode,signed,hb] using hadmit

open Polynomial
open scoped Polynomial

private theorem eval_value (d : ℤ) (x : R) :
    (value S K t d (X : R[X]) (C invOdd)).eval x = value S K t d x invOdd := by
  have hf (s : ℤ) : (factor K t s (X : R[X])).eval x = factor K t s x := by
    by_cases hs : s=t <;> simp [factor,hs]
  by_cases h : d=t <;> simp [value,h,eval_prod,hf]

/-- The normalized local deformation polynomial before evaluation at an
extension-ring point. Local contributions may themselves be polynomials. -/
noncomputable def pointPolynomial (loc : ∀ g k, Rows g k → Bits label g → R[X]) : R[X] :=
  densePoint label owner index (fun g k l c y => C (readColumn g k l c y)) rowBit loc
    (fun g y => C (old g y)) S K i t X (C invOdd) offset

/-- Normalize in the integral lift and reduce, or first reduce all frozen
data and build the local polynomial in the working algebra. -/
theorem map_pointPolynomial {B : Type*} [CommRing B] (red : R →+* B)
    (loc : ∀ g k, Rows g k → Bits label g → R[X]) :
    (pointPolynomial label owner index readColumn rowBit old S K i t invOdd offset loc).map red =
      pointPolynomial label owner index (fun g k l c y => red (readColumn g k l c y))
        rowBit (fun g y => red (old g y)) S K i t (red invOdd) offset
        (fun g k r y => (loc g k r y).map red) := by
  have hf (s : ℤ) : (factor K t s (X : R[X])).map red = factor K t s (X : B[X]) := by
    by_cases h : s=t <;> simp [factor,h,Polynomial.map_ofNat]
  have hk (d : ℤ) : (value S K t d (X:R[X]) (C invOdd)).map red =
      value S K t d (X:B[X]) (C (red invOdd)) := by
    by_cases h : d=t <;> simp [value,h,Polynomial.map_prod,hf,Polynomial.map_ofNat]
  have sel (b : Bool) (f : R[X]) : (select b f).map red = select b (f.map red) := by
    cases b <;> simp [select]
  simp only [pointPolynomial,densePoint,Polynomial.map_sum,Polynomial.map_prod,
    Polynomial.map_mul,Polynomial.map_C,sel,Polynomial.map_add,hk]

theorem eval_pointPolynomial (loc : ∀ g k, Rows g k → Bits label g → R[X]) (x : R) :
    (pointPolynomial label owner index readColumn rowBit old S K i t invOdd offset loc).eval x =
    densePoint label owner index readColumn rowBit (fun g k r y => (loc g k r y).eval x)
      old S K i t x invOdd offset := by
  have sel (b : Bool) (f : R[X]) : (select b f).eval x = select b (f.eval x) := by
    cases b <;> simp [select]
  simp only [pointPolynomial,densePoint,eval_finsetSum,eval_prod,eval_mul,eval_C,sel,
    eval_add,eval_value]

theorem kernel_degree (d : ℤ) (hd : d ∈ S) :
    (value S K t d (X : R[X]) (C invOdd)).natDegree ≤ S.card-1 := by
  have hf (s : ℤ) : (factor K t s (X : R[X])).natDegree ≤ 1 := by
    by_cases h : s=t
    · simpa [factor,h] using (natDegree_X_le (R := R))
    · rw [factor,if_neg h]
      apply natDegree_add_le _ _ |>.trans
      apply max_le
      · simp
      · rw [show (2:R[X])^(K-val2 (t-s)) = C ((2:R)^(K-val2 (t-s))) by rw [map_pow,Polynomial.C_ofNat]]
        exact (natDegree_C_mul_le ..).trans natDegree_X_le
  unfold value
  generalize (if d=t then 0 else K-val2 (t-d)) = e
  rw [show (2:R[X])^e * C invOdd = C ((2:R)^e*invOdd) by rw [map_mul,map_pow,Polynomial.C_ofNat]]
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  simpa [card_erase_of_mem hd] using sum_le_sum (s := S.erase d) (fun s _ => hf s)

theorem point_degree (loc : ∀ g k, Rows g k → Bits label g → R[X])
    (localDegree : ∀ g k r y, (loc g k r y).natDegree ≤ S.card-1)
    (inGrid : ∀ g k r l c, offset g k r l+2^(i+1)*index g k l c ∈ S) :
    (pointPolynomial label owner index readColumn rowBit old S K i t invOdd offset loc).natDegree ≤
      ∑ g, ∑ k, Fintype.card (Rows g k) * (S.card-1) := by
  unfold pointPolynomial densePoint
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply (natDegree_prod_le ..).trans
  apply sum_le_sum
  intro g _
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  apply sum_le_sum
  intro k _
  apply (natDegree_prod_le ..).trans
  rw [show Fintype.card (Rows g k) * (S.card-1) = ∑ _r : Rows g k, (S.card-1) by simp]
  apply sum_le_sum
  intro r _
  have hx := fun l c => kernel_degree (R := R) S K t invOdd _ (inGrid g k r l c)
  have hcross : (∑ l, ∑ c : Cols g k l,
      value S K t (offset g k r l+2^(i+1)*index g k l c) (X:R[X]) (C invOdd) *
      C (readColumn g k l c (groupBits label x (owner g k l)))).natDegree ≤ S.card-1 := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    apply natDegree_sum_le_of_forall_le
    intro c _
    exact (natDegree_mul_C_le ..).trans (hx l c)
  have h := (natDegree_add_le ..).trans (max_le (localDegree g k r (groupBits label x g)) hcross)
  cases hb : rowBit g k r (groupBits label x g) <;> simp only [select,hb,Bool.false_eq_true,ite_false,ite_true]
  · exact (natDegree_sub_le ..).trans (max_le (by simp) h)
  · exact h

theorem jets_from_children [Nontrivial R] (loc : ∀ g k, Rows g k → Bits label g → R[X])
    (xs : List R) (units : xs.Pairwise (fun x y => IsUnit (x-y)))
    (degree : (pointPolynomial label owner index readColumn rowBit old S K i t invOdd offset loc).degree <
      (xs.length : ℕ))
    (hp : (2:R)^p = 0) (hi : i<K) (hw : w ≤ K-i)
    (geometry : ∀ g k r l, let d := offset g k r l
      t-d ≠ 0 ∧ val2 (t-d) ≤ i ∧ d ∈ S ∧
        ∀ c, d + 2^(i+1)*index g k l c ∈ S) :
    PointInterpolation.newton (fun x => childSum label owner index readColumn rowBit
      (fun g k r y => (loc g k r y).eval x) old S K i p w t x invOdd offset) xs =
    pointPolynomial label owner index readColumn rowBit old S K i t invOdd offset loc := by
  apply PointInterpolation.newton_exact _ _ _ units _ degree
  intro x _
  rw [← dense_point_children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi hw geometry]
  exact (eval_pointPolynomial ..).symm

end ModeCount.Packet
