import ModeCount.WholeWordPacking

namespace ModeCount.WholeWord
open Finset
open scoped Classical

def words (r : ℕ) : (a : ℕ) → List (Fin a → Fin r)
  | 0 => [Fin.elim0]
  | a+1 => (List.finRange r).flatMap fun x => (words r a).map (Fin.cons x)

theorem covers (r a : ℕ) (word : Fin a → Fin r) : word ∈ words r a := by
  induction a with
  | zero => simp [words,Subsingleton.elim word Fin.elim0]
  | succ a ih =>
    refine List.mem_flatMap.2 ⟨word 0,by simp,?_⟩
    exact List.mem_map.2 ⟨Fin.tail word,ih _,Fin.cons_self_tail _⟩

variable {K R C : Type*} [Fintype K] [DecidableEq K] [DecidableEq R] [DecidableEq C] [Inhabited K]

def choose (trial : K → ℕ) (all : List K) : K :=
  match all with
  | [] => default
  | w::ws => ws.foldl (fun best next => if trial next<trial best then next else best) w

private theorem fold_min (trial : K → ℕ) (ws : List K) (w : K) :
    let best := ws.foldl (fun best next => if trial next<trial best then next else best) w
    trial best ≤ trial w ∧ ∀ v∈ws,trial best ≤ trial v := by
  induction ws generalizing w with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    let next := if trial x<trial w then x else w
    have h := ih next
    have a : trial next≤trial w ∧ trial next≤trial x := by dsimp [next]; split <;> omega
    refine ⟨h.1.trans a.1,?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with eq|mem
    · subst v; exact h.1.trans a.2
    · exact h.2 _ mem

theorem chosen_le (trial : K → ℕ) (all : List K) (cover : ∀ v,v∈all) (v : K) :
    trial (choose trial all)≤trial v := by
  cases all with
  | nil => simpa using cover v
  | cons w ws =>
    have h := fold_min trial ws w
    rcases List.mem_cons.1 (cover v) with he|he
    · subst v; exact h.1
    · exact h.2 _ he

variable {m : ℕ} (edges : Fin m → Edge R C)
abbrev State (R C K : Type*) := R ⊕ C → Option K

def potential (s : State R C K) := score edges (fun r => s (.inl r)) (fun c => s (.inr c))

def install (s : State R C K) (v : R⊕C) (k : K) := Function.update s v (some k)

theorem mean_install (s : State R C K) (v : R⊕C) (fresh : s v=none) :
    (∑ k, potential edges (install s v k))=Fintype.card K*potential edges s := by
  cases v with
  | inl r =>
    have side k : (fun x => install s (.inl r) k (.inl x)) =
        Function.update (fun x => s (.inl x)) r (some k) := by
      funext x; by_cases h : x=r <;> simp [install,Function.update,h]
    have other k : (fun x => install s (.inl r) k (.inr x))=(fun x => s (.inr x)) := by
      funext x; simp [install,Function.update]
    simp only [potential,side,other]
    exact row_mean edges (fun r => s (.inl r)) (fun c => s (.inr c)) r fresh
  | inr c =>
    have side k : (fun x => install s (.inr c) k (.inr x)) =
        Function.update (fun x => s (.inr x)) c (some k) := by
      funext x; by_cases h : x=c <;> simp [install,Function.update,h]
    have other k : (fun x => install s (.inr c) k (.inl x))=(fun x => s (.inl x)) := by
      funext x; simp [install,Function.update]
    simp only [potential,side,other]
    exact col_mean edges (fun r => s (.inl r)) (fun c => s (.inr c)) c fresh

def step (all : List K) (s : State R C K) (v : R⊕C) :=
  install s v (choose (fun k => potential edges (install s v k)) all)

theorem step_le (all : List K) (cover : ∀ v,v∈all) (s : State R C K) (v : R⊕C) (fresh : s v=none) :
    potential edges (step edges all s v) ≤ potential edges s := by
  have h := Finset.sum_le_sum (s:=univ) (fun k _ => chosen_le (fun l => potential edges (install s v l)) all cover k)
  rw [mean_install edges s v fresh] at h
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos

theorem run_le (all : List K) (cover : ∀ v,v∈all) (vs : List (R⊕C)) (nd : vs.Nodup)
    (s : State R C K) (fresh : ∀ v∈vs,s v=none) :
    potential edges (vs.foldl (step edges all) s) ≤ potential edges s := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.1 nd
    apply (ih tail (step edges all s v) ?_).trans (step_le edges all cover s v (fresh v (by simp)))
    intro x hx
    have ne : x≠v := fun eq => absent (eq ▸ hx)
    simp [step,install,Function.update_of_ne ne,fresh x (by simp [hx])]

end ModeCount.WholeWord
