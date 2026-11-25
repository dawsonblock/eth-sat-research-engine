import ModeCount.Packing

namespace ModeCount.WholeWord
open Finset
open scoped Classical
variable {K V R C : Type*} [Fintype K] [DecidableEq K]

/-- Q times the probability that two endpoint words agree. Repeated endpoints
denote the same random variable. Unknown words on distinct endpoints are independent. -/
def agreement [DecidableEq V] (f : V → Option K) (x y : V) : ℕ :=
  if x=y then Fintype.card K else
    match f x,f y with
    | some a,some b => if a=b then Fintype.card K else 0
    | _,_ => 1

theorem agreement_comm [DecidableEq V] (f : V → Option K) (x y : V) :
    agreement f x y=agreement f y x := by
  by_cases h : x=y
  · subst y; rfl
  · cases hx : f x <;> cases hy : f y <;> simp [agreement,h,Ne.symm h,hx,hy,eq_comm]

theorem agreement_mean [DecidableEq V] (f : V → Option K) (v x y : V) (fresh : f v=none) :
    (∑ k : K, agreement (Function.update f v (some k)) x y) = Fintype.card K * agreement f x y := by
  by_cases h : x=y
  · subst y; simp [agreement]
  by_cases hx : x=v
  · subst x
    cases hy : f y <;> simp [agreement,h,Function.update_of_ne (Ne.symm h),hy,fresh]
  by_cases hy : y=v
  · subst y
    cases hx' : f x <;> simp [agreement,h,Function.update_of_ne h,hx',fresh]
  simp [agreement,h,Function.update_of_ne hx,Function.update_of_ne hy]

variable [DecidableEq R] [DecidableEq C]
abbrev Edge (R C : Type*) := R × C
def pair (f : R → Option K) (g : C → Option K) (e e' : Edge R C) :=
  agreement f e.1 e'.1 * agreement g e.2 e'.2

variable {m : ℕ} (edges : Fin m → Edge R C)

def score (f : R → Option K) (g : C → Option K) : ℕ :=
  ∑ i, ∑ j, pair f g (edges i) (edges j)

/-- Python charges the diagonal just once and visits the earlier positions
of each occurrence. Equal endpoint pairs keep their distinct positions. -/
theorem triangular_score (f : R → Option K) (g : C → Option K) :
    score edges f g = m*(Fintype.card K)^2 +
      ∑ i, ∑ j : Fin m, if j < i then 2*pair f g (edges i) (edges j) else 0 := by
  let t := fun i j => pair f g (edges i) (edges j)
  let lo := fun i j : Fin m => if j < i then t i j else 0
  have symm (i j) : t i j=t j i := by
    unfold t pair
    rw [agreement_comm f,agreement_comm g]
  have split (i j) : t i j = (if i=j then (Fintype.card K)^2 else 0)+lo i j+lo j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [lo,h,h.ne,not_lt_of_gt h,symm j i]
    · subst j; simp [lo,t,pair,agreement,pow_two]
    · simp [lo,h,h.ne',not_lt_of_gt h]
  have diag : (∑ i : Fin m, ∑ j : Fin m, if i=j then (Fintype.card K)^2 else 0) = m*(Fintype.card K)^2 := by simp
  have twice (i j) : (if j < i then 2*t i j else 0) = lo i j+lo i j := by by_cases h : j < i <;> simp [h,lo,two_mul]
  change (∑ i, ∑ j, t i j) = _ + ∑ i, ∑ j, if j < i then 2*t i j else 0
  conv_lhs => enter [2,i,2,j]; rw [split i j]
  simp only [twice,sum_add_distrib,diag]
  rw [sum_comm (f:=fun i j => lo j i)]
  omega

theorem row_mean (f : R → Option K) (g : C → Option K) (v : R) (fresh : f v=none) :
    (∑ k : K, score edges (Function.update f v (some k)) g) = Fintype.card K * score edges f g := by
  unfold score pair
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,agreement_mean _ _ _ _ fresh,Nat.mul_assoc]

theorem col_mean (f : R → Option K) (g : C → Option K) (v : C) (fresh : g v=none) :
    (∑ k : K, score edges f (Function.update g v (some k))) = Fintype.card K * score edges f g := by
  unfold score pair
  rw [sum_comm]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,agreement_mean _ _ _ _ fresh]
  ring


def graph : TensorGraph (Fin m) R C := ⟨fun i => (edges i).1,fun i => (edges i).2⟩

theorem complete_score [Fintype R] [Fintype C] (f : R → K) (g : C → K) :
    score edges (some ∘ f) (some ∘ g) =
      Fintype.card K ^ 2 * ∑ γ, (load (graph edges) univ f g γ)^2 := by
  have h : (∑ γ, (load (graph edges) univ f g γ)^2) =
      ∑ i, ∑ j, if f (edges i).1=f (edges j).1 ∧ g (edges i).2=g (edges j).2 then 1 else 0 := by
    exact_mod_cast (sum_load_sq (graph edges) univ f g)
  rw [h]
  unfold score
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold pair agreement
  by_cases hr : (edges i).1=(edges j).1 <;> by_cases hc : (edges i).2=(edges j).2 <;>
    simp [Function.comp_def,hr,hc,pow_two] <;> split_ifs <;> simp_all

theorem initial_bound [Nonempty K] (Δ : ℕ)
    (rows : ∀ x, (univ.filter (fun j => (edges j).1=x)).card≤Δ)
    (cols : ∀ y, (univ.filter (fun j => (edges j).2=y)).card≤Δ) :
    score edges (fun _ => (none : Option K)) (fun _ => none) ≤
      m^2+2*m*Δ*(Fintype.card K)^2 := by
  let Q := Fintype.card K
  let I := fun (a b : R) => if b=a then 1 else 0
  let J := fun (a b : C) => if b=a then 1 else 0
  have row (i : Fin m) : (∑ j, I (edges i).1 (edges j).1)≤Δ := by
    simpa only [card_filter,I] using rows (edges i).1
  have col (i : Fin m) : (∑ j, J (edges i).2 (edges j).2)≤Δ := by
    simpa only [card_filter,J] using cols (edges i).2
  have nonzero : 0<Q := Fintype.card_pos
  have one (i j : Fin m) : pair (fun _ => (none : Option K)) (fun _ => none) (edges i) (edges j) ≤
      1+(I (edges i).1 (edges j).1 + J (edges i).2 (edges j).2)*Q^2 := by
    change _ ≤ _
    unfold pair agreement
    by_cases hr : (edges i).1=(edges j).1 <;> by_cases hc : (edges i).2=(edges j).2 <;>
      simp [hr,hc,I,J,eq_comm,Q,pow_two] <;> nlinarith
  have localBound (i : Fin m) : (∑ j, pair (fun _ => (none : Option K)) (fun _ => none) (edges i) (edges j)) ≤ m+2*Δ*Q^2 := by
    refine (sum_le_sum (fun j _ => one i j)).trans ?_
    rw [sum_add_distrib,←sum_mul,sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := row i; have := col i; omega)) _
  refine (sum_le_sum (fun i _ => localBound i)).trans ?_
  simp [Q,pow_two]; ring_nf; omega

end ModeCount.WholeWord
