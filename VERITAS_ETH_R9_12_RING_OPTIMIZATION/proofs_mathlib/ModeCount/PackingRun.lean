import ModeCount.ExecutableLabeler
namespace ModeCount.WholeWord
open Finset
open scoped Classical
variable {K R C : Type*} [Fintype K] [DecidableEq K] [Inhabited K]
  [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {m : ℕ} (edges : Fin m → Edge R C)

def incident (v : R⊕C) := ∃ i, v=Sum.inl (edges i).1 ∨ v=Sum.inr (edges i).2

private theorem isolated (v : R⊕C) (missing : ¬incident edges v) (s : State R C K) (k : K) :
    potential edges (install s v k)=potential edges s := by
  have r (i : Fin m) : Sum.inl (edges i).1≠v := fun h => missing ⟨i,Or.inl h.symm⟩
  have c (i : Fin m) : Sum.inr (edges i).2≠v := fun h => missing ⟨i,Or.inr h.symm⟩
  unfold potential score
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [pair,agreement,install,Function.update_of_ne,r,c]

noncomputable def selected (all : List K) (s : State R C K) (v : R⊕C) :=
  if incident edges v then choose (fun k => potential edges (install s v k)) all else default
noncomputable def assign (all : List K) (s : State R C K) (v : R⊕C) :=
  install s v (selected edges all s v)

private theorem assign_le (all : List K) (cover : ∀ k,k∈all) (s : State R C K) (v : R⊕C) (fresh : s v=none) :
    potential edges (assign edges all s v)≤potential edges s := by
  by_cases h : incident edges v
  · simpa [assign,selected,h,step] using step_le edges all cover s v fresh
  · simp [assign,selected,h,isolated edges v h]

private theorem traverse (all : List K) (cover : ∀ k,k∈all) (vs : List (R⊕C)) (nd : vs.Nodup)
    (s : State R C K) (fresh : ∀ v∈vs,s v=none) :
    let done := vs.foldl (assign edges all) s
    potential edges done ≤ potential edges s ∧ ∀ v, done v=none ↔ v∉vs ∧ s v=none := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.1 nd
    let s' := assign edges all s v
    have h := ih tail s' (fun x hx => by
      have ne : x≠v := fun eq => absent (eq ▸ hx)
      simp [s',assign,install,Function.update_of_ne ne,fresh x (by simp [hx])])
    refine ⟨h.1.trans (assign_le edges all cover s v (fresh v (by simp))),?_⟩
    intro x
    change (vs.foldl _ s') x=none ↔ _
    rw [h.2]
    by_cases eq : x=v
    · subst x; simp [s',assign,install]
    · simp [s',assign,install,Function.update_of_ne eq,eq,and_comm]

def read (s : State R C K) (v : R⊕C) := (s v).getD default

/-- The algorithm's final score and variance bound, for every duplicate-free
order covering the vertices. Isolated vertices may take the fixed default. -/
theorem packing_variance (all : List K) (cover : ∀ k,k∈all) (vs : List (R⊕C))
    (nd : vs.Nodup) (complete : ∀ v,v∈vs) (Δ : ℕ)
    (rows : ∀ x,(univ.filter fun i => (edges i).1=x).card≤Δ)
    (cols : ∀ y,(univ.filter fun i => (edges i).2=y).card≤Δ) :
    let done := vs.foldl (assign edges all) (fun _ => none)
    let f := fun x => read done (.inl x)
    let g := fun y => read done (.inr y)
    score edges (some ∘ f) (some ∘ g) = (Fintype.card K)^2 * ∑ γ,(load (graph edges) univ f g γ)^2 ∧
    (∑ γ, ((load (graph edges) univ f g γ:ℝ) - m/(Fintype.card K:ℝ)^2)^2) ≤ 2*m*Δ := by
  let done := vs.foldl (assign edges all) (fun _ => none)
  let f := fun x => read done (.inl x)
  let g := fun y => read done (.inr y)
  have tr := traverse edges all cover vs nd (fun _ => none) (by simp)
  have allDone (v) : some (read done v)=done v := by
    have present : done v≠none := fun h => (tr.2 v |>.mp h).1 (complete v)
    unfold read
    cases h : done v <;> simp_all
  have bound := tr.1.trans (initial_bound (K:=K) edges Δ rows cols)
  change score edges (fun x => done (.inl x)) (fun y => done (.inr y)) ≤ _ at bound
  rw [show (fun x => done (.inl x))=some ∘ f from funext (fun x => (allDone _).symm),
    show (fun y => done (.inr y))=some ∘ g from funext (fun y => (allDone _).symm),
    complete_score] at bound
  refine ⟨complete_score edges f g,?_⟩
  have variance := variance_eq (graph edges) univ f g
  simp only [card_univ,Fintype.card_fin] at variance
  change (∑ γ, ((load (graph edges) univ f g γ:ℝ) - m/(Fintype.card K:ℝ)^2)^2) ≤ _
  rw [variance]
  have positive : 0<(Fintype.card K:ℝ)^2 := by exact_mod_cast pow_pos Fintype.card_pos 2
  have hr : (Fintype.card K:ℝ)^2 * (∑ γ, (load (graph edges) univ f g γ:ℝ)^2) ≤
      (m:ℝ)^2+2*m*Δ*(Fintype.card K:ℝ)^2 := by exact_mod_cast bound
  have hr' : (∑ γ,(load (graph edges) univ f g γ:ℝ)^2) ≤
      ((m:ℝ)^2+2*m*Δ*(Fintype.card K:ℝ)^2)/(Fintype.card K:ℝ)^2 :=
    (le_div_iff₀ positive).2 ((mul_comm _ _).le.trans hr)
  rw [add_div,mul_div_cancel_right₀ _ positive.ne'] at hr'
  linarith

end ModeCount.WholeWord
