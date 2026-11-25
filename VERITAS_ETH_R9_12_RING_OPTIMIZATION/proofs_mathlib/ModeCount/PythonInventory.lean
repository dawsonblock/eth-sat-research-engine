import Mathlib
namespace ModeCount.PythonInventory
open Finset
abbrev Ordered (r : ℕ) := Fin r × Fin r
abbrev Symbol (r : ℕ) := {v : Ordered r // v.1≤v.2}

def sortPair {r : ℕ} (v : Ordered r) : Symbol r :=
  ⟨(min v.1 v.2,max v.1 v.2),min_le_max⟩

abbrev Orient {r : ℕ} (v : Symbol r) := {b : Bool // v.val.1=v.val.2 → b=false}

def oriented {r : ℕ} : Ordered r ≃ (Σ v : Symbol r, Orient v) where
  toFun v := ⟨sortPair v, ⟨decide (v.2<v.1),by
    intro eq
    change min v.1 v.2 = max v.1 v.2 at eq
    by_cases h : v.2<v.1
    · rw [min_eq_right h.le,max_eq_left h.le] at eq
      exact False.elim (h.ne eq)
    · simp [h]⟩⟩
  invFun v := if v.2.val then v.1.val.swap else v.1.val
  left_inv v := by
    rcases v with ⟨x,y⟩
    by_cases h : y<x
    · simp [sortPair,h,min_eq_right h.le,max_eq_left h.le,Prod.swap]
    · simp [sortPair,h,min_eq_left (le_of_not_gt h),max_eq_right (le_of_not_gt h)]
  right_inv := by
    rintro ⟨⟨⟨x,y⟩,h⟩,⟨b,hb⟩⟩
    change x≤y at h
    cases b
    · simp [sortPair,min_eq_left h,max_eq_right h,not_lt_of_ge h]
      exact (Subtype.heq_iff_coe_eq (by intro b; simp [sortPair,min_eq_left h,max_eq_right h])).2 rfl
    · have lt : x<y := lt_of_le_of_ne h (by intro he; exact Bool.noConfusion (hb he))
      simp [sortPair,lt,min_eq_right h,max_eq_left h,Prod.swap]
      exact (Subtype.heq_iff_coe_eq (by intro b; simp [sortPair,min_eq_right h,max_eq_left h])).2 rfl

theorem orientations {r : ℕ} (v : Symbol r) :
    Fintype.card (Orient v) = if v.val.1=v.val.2 then 1 else 2 := by
  classical
  rw [Fintype.card_subtype]
  by_cases h : v.val.1=v.val.2 <;> simp [h] <;> decide

abbrev Pattern (r a : ℕ) := Fin a → Symbol r
def equalCount {r a : ℕ} (p : Pattern r a) :=
  (univ.filter (fun i => (p i).val.1=(p i).val.2)).card
def blocks {r a : ℕ} (H : ℕ) (p : Pattern r a) := H/2^(equalCount p)

theorem factor {r a : ℕ} (p : Pattern r a) :
    Fintype.card ((i : Fin a) → Orient (p i))=2^(a-equalCount p) := by
  classical
  rw [Fintype.card_pi]
  simp_rw [orientations]
  let same := fun i => (p i).val.1=(p i).val.2
  have h := Finset.prod_filter_mul_prod_filter_not (s:=univ) same
    (fun i => if same i then 1 else (2:ℕ))
  have split := Finset.card_filter_add_card_filter_not (s:=univ) same
  have count : (univ.filter (fun i => ¬same i)).card=a-equalCount p := by
    change _=a-(univ.filter same).card
    simp only [card_univ,Fintype.card_fin] at split
    omega
  change (∏ i, if same i then 1 else 2)=_
  rw [←h]
  have yes : (∏ i ∈ univ.filter same, if same i then 1 else (2:ℕ))=1 :=
    prod_eq_one (fun i hi => if_pos (mem_filter.mp hi).2)
  have no : (∏ i ∈ univ.filter (fun i => ¬same i), if same i then 1 else (2:ℕ))=
      ∏ _i ∈ univ.filter (fun i => ¬same i), (2:ℕ) :=
    prod_congr rfl (fun i hi => if_neg (mem_filter.mp hi).2)
  rw [yes,no,prod_const,count,one_mul]

/-- There are H/2^e packet indices in a sorted pattern with e equal
coordinates. Summing all pattern blocks includes completely padded packets. -/
theorem inventory (r a h : ℕ) :
    (∑ p : Pattern r a, blocks (h*2^a) p) * 2^a = (h*2^a)*(r^a)^2 := by
  classical
  have ea (p : Pattern r a) : equalCount p≤a := by
    simpa [equalCount] using (card_le_card (filter_subset (fun i => (p i).val.1=(p i).val.2) univ))
  have num (p : Pattern r a) : blocks (h*2^a) p=h*Fintype.card ((i:Fin a) → Orient (p i)) := by
    have powers : 2^a=2^(a-equalCount p)*2^(equalCount p) := by
      rw [←pow_add,Nat.sub_add_cancel (ea p)]
    rw [blocks,factor,powers,←Nat.mul_assoc,Nat.mul_div_cancel _ (by positivity)]
  let e : (Fin a → Ordered r) ≃ (Σ p : Pattern r a, (i:Fin a) → Orient (p i)) :=
    { toFun := fun v => ⟨fun i => (oriented (v i)).1,fun i => (oriented (v i)).2⟩
      invFun := fun p i => oriented.symm ⟨p.1 i,p.2 i⟩
      left_inv := by intro v; funext i; simp
      right_inv := by
        rintro ⟨p,bs⟩
        have h : (fun i => oriented (oriented.symm ⟨p i,bs i⟩)) =
            (fun i => (⟨p i,bs i⟩ : Σ v : Symbol r, Orient v)) := by funext i; simp
        exact congrArg (fun v : Fin a → Σ z : Symbol r, Orient z =>
          (⟨fun i => (v i).1,fun i => (v i).2⟩ : Σ z : Pattern r a, (i:Fin a) → Orient (z i))) h }
  have card := Fintype.card_congr e
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma] at card
  simp_rw [num]
  rw [←mul_sum,←card]
  ring

end ModeCount.PythonInventory
