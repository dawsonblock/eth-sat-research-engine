import ModeCount.TannerClause

namespace ModeCount.TannerUnits
open Finset SourceCNF TannerClause
open scoped Classical
noncomputable section
variable {n : ℕ}

def forced (rows : List (List ℤ)) (b : Bool) : Finset (Fin n) :=
  univ.filter fun i => [if b then lit i else -lit i]∈rows

def count (n : ℕ) (rows : List (List ℤ)) :=
  let p := forced (n:=n) rows true
  let q := forced (n:=n) rows false
  if []∈rows ∨ ¬Disjoint p q then 0 else 2^(n-(p∪q).card)

private theorem sign_value (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    litHolds (lookup n x) (if b then lit i else -lit i) ↔ x i=b := by
  have pos : (0:ℤ)<lit i := by change (0:ℤ)<(i.val:ℤ)+1; omega
  have abs : (lit i).natAbs=i.val+1 := rfl
  cases b
  · simp only [Bool.false_eq_true,ite_false,litHolds,Int.natAbs_neg,abs,
      decide_eq_false (show ¬0 < -lit i by omega)]
    simp [lookup,i.isLt]
  · simp [litHolds,pos,abs,lookup,i.isLt]

private theorem sign_cover (z : ℤ) (valid : DIMACSBody.legal n z) :
    ∃ (i : Fin n) (b : Bool), z=if b then lit i else -lit i := by
  rcases valid with ⟨nz,bound⟩
  cases z with
  | ofNat k =>
    cases k with
    | zero => simp at nz
    | succ k => exact ⟨⟨k,bound⟩,true,rfl⟩
  | negSucc k => exact ⟨⟨k,bound⟩,false,rfl⟩

private theorem models (rows : List (List ℤ)) (valid : DIMACSBody.valid n rows)
    (unit : ∀ r∈rows,r.length≤1) (nonempty : []∉rows) (x : Fin n → Bool) :
    rawHolds (lookup n x) rows ↔ ∀ b i,i∈forced rows b → x i=b := by
  constructor
  · intro ok b i member
    have hit := ok _ (mem_filter.mp member).2
    obtain ⟨z,hz,pass⟩ := hit
    obtain rfl := List.mem_singleton.mp hz
    exact (sign_value x i b).mp pass
  · intro ok r hr
    cases r with
    | nil => exact (nonempty hr).elim
    | cons z tail =>
      have h := unit _ hr
      have e : tail=[] := List.length_eq_zero_iff.mp (by simpa using h)
      subst tail
      obtain ⟨i,b,hi⟩ := sign_cover z (valid _ hr z (by simp))
      subst z
      exact ⟨_,by simp,(sign_value x i b).mpr (ok b i (mem_filter.mpr ⟨mem_univ _,hr⟩))⟩

theorem exact_count (rows : List (List ℤ)) (valid : DIMACSBody.valid n rows)
    (unit : ∀ r∈rows,r.length≤1) :
    count n rows=Nat.card {x : Fin n → Bool // rawHolds (lookup n x) rows} := by
  let p := forced (n:=n) rows true
  let q := forced (n:=n) rows false
  change (if []∈rows ∨ ¬Disjoint p q then 0 else 2^(n-(p∪q).card))=_
  by_cases empty : []∈rows
  · letI : IsEmpty {x : Fin n → Bool // rawHolds (lookup n x) rows} :=
      ⟨fun x => by obtain ⟨_,h,_⟩ := x.property _ empty; simpa using h⟩
    simp [empty]
  by_cases dis : Disjoint p q
  · rw [if_neg (by simp [empty,dis])]
    let free := (p∪q)ᶜ
    let extend (f : {i // i∈free} → Bool) (i : Fin n) :=
      if h : i∈free then f ⟨i,h⟩ else decide (i∈p)
    have ok (f) : rawHolds (lookup n (extend f)) rows := by
      apply (models rows valid unit empty _).mpr
      intro b i hi
      cases b
      · have hq : i∈q := hi
        have hp : i∉p := fun h => Finset.disjoint_left.mp dis h hq
        simp [extend,free,hp,hq]
      · have hp : i∈p := hi
        simp [extend,free,hp]
    let equiv : ({i // i∈free} → Bool) ≃ {x : Fin n → Bool // rawHolds (lookup n x) rows} :=
      { toFun := fun f => ⟨extend f,ok f⟩
        invFun := fun x i => x.val i.val
        left_inv := fun f => by funext i; simp [extend,i.property]
        right_inv := fun x => by
          apply Subtype.ext
          funext i
          by_cases h : i∈free
          · simp [extend,h]
          · have forcedAt := (models rows valid unit empty _).mp x.property
            by_cases hp : i∈p
            · simpa [extend,h,hp] using (forcedAt true i hp).symm
            · have hq : i∈q := by simpa [free,hp] using h
              simpa [extend,h,hp] using (forcedAt false i hq).symm }
    rw [←Nat.card_congr equiv]
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      free,Finset.card_compl,Fintype.card_fin]
  · obtain ⟨i,hp,hq⟩ := Finset.not_disjoint_iff.mp dis
    letI : IsEmpty {x : Fin n → Bool // rawHolds (lookup n x) rows} :=
      ⟨fun x => by
        have h := (models rows valid unit empty _).mp x.property
        have pval := h true i hp
        have qval := h false i hq
        simp_all⟩
    simp [dis]

end
end ModeCount.TannerUnits
