import ModeCount.SparseQueryValue

namespace ModeCount.SparseDegreeCutoff
open Finset SparseQueryValue Polynomial
open scoped Polynomial Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- A Boolean monomial on a set of distinct free variables. -/
def mono (w : Finset V) (b : R) (x : Finset V) : R := if w ⊆ x then b else 0

/-- Every summand has Boolean degree at most k(d+2j) in jet order j. -/
inductive Table (k : ℕ) (z : R) (d : ℕ) : (Finset V → R) → Prop where
  | atom (w : Finset V) (j : ℕ) (b : R) (small : w.card ≤ k*(d+2*j)) :
      Table k z d (mono w (z^j*b))
  | zero : Table k z d 0
  | add {f g} : Table k z d f → Table k z d g → Table k z d (f+g)

private theorem mono_mul (s t : Finset V) (a b : R) :
    mono s a * mono t b = mono (s∪t) (a*b) := by
  funext x
  by_cases hs : s ⊆ x <;> by_cases ht : t ⊆ x <;> simp [Pi.mul_apply,mono,union_subset_iff,hs,ht]

private theorem table_mul {k d e : ℕ} {z : R} {f g : Finset V → R}
    (hf : Table k z d f) (hg : Table k z e g) : Table k z (d+e) (f*g) := by
  induction hf with
  | zero => simpa using Table.zero
  | add h₁ h₂ ih₁ ih₂ => simpa [add_mul] using Table.add ih₁ ih₂
  | atom w j b small =>
    induction hg with
    | zero => simpa using Table.zero
    | add h₁ h₂ ih₁ ih₂ => simpa [mul_add] using Table.add ih₁ ih₂
    | atom t l c bound =>
      rw [mono_mul,show z^j*b*(z^l*c)=z^(j+l)*(b*c) by rw [pow_add]; ring]
      apply Table.atom
      calc
        _ ≤ w.card+t.card := card_union_le _ _
        _ ≤ k*(d+2*j)+k*(e+2*l) := Nat.add_le_add small bound
        _ = _ := by ring

private theorem table_const (k d : ℕ) (z c : R) :
    Table (V:=V) k z d (fun _ => c) := by
  have hm : mono (∅ : Finset V) c = fun _ => c := by funext; simp [mono]
  simpa [hm] using (Table.atom (V:=V) (k:=k) (z:=z) (d:=d) ∅ 0 c (by simp))

private theorem shift {k d : ℕ} {z : R} {f : Finset V → R} (hf : Table k z (d+2) f) :
    Table k z d ((fun _ => z)*f) := by
  induction hf with
  | zero => simpa using Table.zero
  | add _ _ h₁ h₂ => simpa [mul_add] using Table.add h₁ h₂
  | atom w j b small =>
    have eq : (fun _ => z)*mono w (z^j*b) = mono w (z^(j+1)*b) := by
      funext x; by_cases h : w⊆x <;> simp [mono,h,pow_succ,mul_left_comm,mul_comm,mul_assoc]
    rw [eq]
    exact Table.atom _ _ _ (by convert small using 1 <;> ring)

private theorem hits_table (k : ℕ) (z : R) (ms : Finset (Finset V))
    (deg : ∀ w∈ms, w.card ≤ k) :
    Table k z 1 (fun x => (hits ms x : R)) := by
  classical
  induction ms using Finset.induction_on with
  | empty => convert (Table.zero (V:=V) (k:=k) (z:=z) (d:=1)) using 1; funext x; simp [hits]
  | @insert w ms fresh ih =>
    have atom := Table.atom (k:=k) (z:=z) (d:=1) w 0 1 (by simpa using deg w (mem_insert_self ..))
    have rest := ih (fun t ht => deg t (mem_insert_of_mem ht))
    convert Table.add atom rest using 1
    funext x
    by_cases h : w⊆x <;> simp [hits,mono,filter_insert,fresh,h,add_comm]

private theorem affine (q : ℤ[X]) : ∃ a b : ℤ, q %ₘ h = C a + C b * X := by
  have low : (X:ℤ[X]).degree < (2:ℕ) := by simp
  have mon : h.Monic := monic_X_pow_sub low
  have hd : h.degree=2 := by
    unfold h; rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low),degree_X_pow]; rfl
  have deg := degree_modByMonic_lt q mon
  rw [hd] at deg
  obtain ⟨b,a,eq⟩ := exists_eq_X_add_C_of_natDegree_le_one (p:=q %ₘ h) (by
    by_cases hz : q %ₘ h = 0
    · simp [hz]
    · have := (natDegree_lt_iff_degree_lt hz).mpr (show (q %ₘ h).degree < (2 : ℕ) from deg)
      omega)
  exact ⟨a,b,eq.trans (add_comm ..)⟩

private theorem digit_table {k : ℕ} (z : R) (y : Finset V → R) (hy : Table k z 1 y)
    (n : ℕ) (q : ℤ[X]) :
    Table k z 1 (fun x => digits (y x) (z*(y x*(y x-1))) n q) := by
  induction n generalizing q with
  | zero => exact Table.zero
  | succ n ih =>
    obtain ⟨a,b,rem⟩ := affine q
    have linear := table_mul (table_const (V:=V) k 0 z (b:R)) hy
    have minus : Table k z 1 (y+(fun _ => -1)) := .add hy (table_const ..)
    have quadratic := table_mul hy minus
    have step := shift (d:=0) quadratic
    have tail := table_mul step (ih (q /ₘ h))
    convert Table.add (Table.add (table_const (V:=V) k 1 z (a:R)) linear) tail using 1
    funext x
    simp only [digits,rem,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom,Pi.add_apply,Pi.mul_apply,sub_eq_add_neg]

private theorem row_table (k n : ℕ) (ms : Finset (Finset V))
    (deg : ∀ w∈ms, w.card ≤ k) :
    Table k (AdjoinRoot.root (X^(n+1) : (Word n)[X])) 1 (fun x => storedFactor n (hits ms x)) := by
  simpa [storedFactor] using digit_table _ _ (hits_table k _ ms deg) (n+1) (poly (n+1))

/-- After coefficient extraction, m counts incidences across distinct rows. -/
inductive Terms (k : ℕ) (z : R) (d m : ℕ) : R → Prop where
  | atom (j : ℕ) (b : R) (small : m ≤ k*(d+2*j)) : Terms k z d m (z^j*b)
  | zero : Terms k z d m 0
  | add {a b} : Terms k z d m a → Terms k z d m b → Terms k z d m (a+b)

private theorem mono_zero (s w : Finset V) (b : R) (large : w.card < s.card) :
    SparseIncidences.coefficient (mono w b) s = 0 := by
  classical
  obtain ⟨a,ha,hw⟩ := not_subset.mp (fun h : s⊆w => Nat.not_le_of_gt large (card_le_card h))
  rw [←insert_erase ha,SparseIncidences.split _ _ _ (by simp)]
  have same : (fun x => mono w b (insert a x)) = mono w b := by
    funext x
    have eq : w⊆insert a x ↔ w⊆x := ⟨fun h t ht => (mem_insert.mp (h ht)).resolve_left
      (fun e => hw (e ▸ ht)),fun h => h.trans (subset_insert ..)⟩
    simp [mono,eq]
  rw [same,sub_self]

private theorem row_terms {k d : ℕ} {z : R} {f : Finset V → R} (hf : Table k z d f) (s : Finset V) :
    Terms k z d s.card (SparseIncidences.coefficient f s) := by
  induction hf with
  | zero => simpa [SparseIncidences.coefficient] using Terms.zero
  | add _ _ h₁ h₂ => simpa [SparseIncidences.coefficient,mul_add,sum_add_distrib] using Terms.add h₁ h₂
  | atom w j b bound =>
    by_cases small : s.card ≤ w.card
    · have scale : SparseIncidences.coefficient (mono w (z^j*b)) s =
          z^j*SparseIncidences.coefficient (mono w b) s := by
        unfold SparseIncidences.coefficient
        rw [mul_sum]
        apply sum_congr rfl; intro t _
        by_cases valid : w⊆t <;> simp [mono,valid] <;> ring
      rw [scale]
      exact Terms.atom _ _ (small.trans bound)
    · rw [mono_zero _ _ _ (Nat.lt_of_not_ge small)]
      exact Terms.zero

private theorem terms_mul {k d e m n : ℕ} {z a b : R}
    (ha : Terms k z d m a) (hb : Terms k z e n b) : Terms k z (d+e) (m+n) (a*b) := by
  induction ha with
  | zero => simpa using Terms.zero
  | add _ _ ih₁ ih₂ => simpa [add_mul] using Terms.add ih₁ ih₂
  | atom j x left =>
    induction hb with
    | zero => simpa using Terms.zero
    | add _ _ ih₁ ih₂ => simpa [mul_add] using Terms.add ih₁ ih₂
    | atom l y right =>
      rw [show z^j*x*(z^l*y)=z^(j+l)*(x*y) by rw [pow_add]; ring]
      exact Terms.atom _ _ ((Nat.add_le_add left right).trans_eq (by ring))

variable {I : Type*} [Fintype I] [DecidableEq I] [Fintype V]

theorem omitted_product (ms : I → Finset (Finset V)) (s : I → Finset V) (k n : ℕ)
    (deg : ∀ i w, w∈ms i → w.card ≤ k)
    (large : k*(Fintype.card I+2*n) < ∑ i,(s i).card) :
    (∏ i,SparseIncidences.coefficient (fun x => storedFactor n (hits (ms i) x)) (s i))=0 := by
  classical
  let z := AdjoinRoot.root (X^(n+1) : (Word n)[X])
  let c := fun i => SparseIncidences.coefficient (fun x => storedFactor n (hits (ms i) x)) (s i)
  have acc (t : Finset I) : Terms k z t.card (∑ i∈t,(s i).card) (∏ i∈t,c i) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Terms.atom (k:=k) (z:=z) (d:=0) (m:=0) 0 1 (by simp))
    | @insert i t hi ih =>
      simpa [hi,Nat.add_comm] using terms_mul (row_terms (row_table k n _ (deg i)) (s i)) ih
  have nilp : z^(n+1)=0 := by
    simpa only [map_pow,AdjoinRoot.mk_X,z] using (AdjoinRoot.mk_self (f:=(X^(n+1) : (Word n)[X])))
  have kill {d m : ℕ} {x : Jet n} (hx : Terms k z d m x) (big : k*(d+2*n)<m) : x=0 := by
    induction hx with
    | zero => rfl
    | add _ _ h₁ h₂ => simp [h₁,h₂]
    | atom j b small =>
      have high : n+1 ≤ j := by
        by_contra! h
        exact (Nat.not_le_of_gt big) (small.trans (Nat.mul_le_mul_left _ (by omega)))
      rw [pow_eq_zero_of_le high nilp,zero_mul]
  exact kill (acc univ) (by simpa using large)

/-- Source's total degree cap recovers the same exact integer as the full sum. -/
theorem capped_count (ms : I → Finset (Finset V)) (k n : ℕ) (enough : Fintype.card V ≤ n)
    (deg : ∀ i w, w∈ms i → w.card ≤ k) :
    let choices := (univ : Finset (I → Finset V)).filter fun s =>
      ∑ i,(s i).card ≤ k*(Fintype.card I+2*n)
    (storedRead n (∑ s∈choices, if ∀ i,s i⊆scope (ms i) then
      (2:Jet n)^(Fintype.card V-(univ.biUnion s).card) *
        ∏ i,SparseIncidences.coefficient (fun x => storedFactor n (hits (ms i) x)) (s i)
      else 0)).val = (models ms).card := by
  classical
  rw [←stored_exact_count_at n ms enough]
  dsimp only
  unfold storedValueAt
  congr 2
  apply sum_subset (filter_subset ..)
  intro s _ miss
  simp only [mem_filter,mem_univ,true_and,not_le] at miss
  rw [omitted_product ms s k _ deg miss,mul_zero,ite_self]

end
end ModeCount.SparseDegreeCutoff
