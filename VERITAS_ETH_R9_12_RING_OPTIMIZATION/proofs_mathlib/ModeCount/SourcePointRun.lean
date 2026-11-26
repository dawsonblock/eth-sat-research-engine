import ModeCount.OrderedPoint

namespace ModeCount.SourcePointRun

/-- A child primitive either returns its value or raises an exception. Fold
the source loops in order; an exceptional step does not visit the suffix. -/
def visitList {ι A ε : Type*} (step : A → ι → Except ε A) : A → List ι → Except ε A
  | a, [] => .ok a
  | a, i::rest =>
      match step a i with
      | .error e => .error e
      | .ok b => visitList step b rest

theorem visitList_ok {ι A ε : Type*} (step : A → ι → Except ε A)
    (op : A → ι → A) (sound : ∀ a i b, step a i = .ok b → b=op a i)
    (xs : List ι) (a b : A) (h : visitList step a xs = .ok b) :
    b = xs.foldl op a := by
  induction xs generalizing a with
  | nil => simpa [visitList] using h.symm
  | cons x xs ih =>
    rw [visitList] at h
    split at h
    · contradiction
    · rename_i c hc
      rw [sound _ _ _ hc] at h
      exact ih _ h

theorem visitList_total {ι A ε : Type*} (step : A → ι → Except ε A)
    (total : ∀ a i, ∃ b, step a i = .ok b) (a : A) (xs : List ι) :
    ∃ b, visitList step a xs = .ok b := by
  induction xs generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons i xs ih =>
    obtain ⟨b,h⟩ := total a i
    simpa only [visitList,h] using ih b

theorem short_circuit {ι A ε : Type*} (step : A → ι → Except ε A)
    (before after : List ι) (x : ι) (a b : A) (e : ε)
    (h : visitList step a before = .ok b) (stop : step b x = .error e) :
    visitList step a (before ++ x::after) = .error e := by
  induction before generalizing a with
  | nil =>
    simp [visitList] at h
    subst b; simp [visitList,stop]
  | cons i xs ih =>
    rw [visitList] at h
    simp only [List.cons_append,visitList]
    split at h
    · contradiction
    · rename_i c hc
      exact ih _ h

structure Counters (A : Type*) where
  value : A
  calls : ℕ
  adds : ℕ
  muls : ℕ
deriving Repr

/-- Visits include children whose predecessor has returned zero. Counters
measure local operations, independently of work inside the child callback. -/
def runPoint {β G A ε : Type*} [CommSemiring A] (rows : List β) (groups : List G)
    (child : β → G → Except ε A) : Except ε (Counters A) :=
  visitList (fun total b =>
    match visitList (fun (term : A × ℕ) g =>
      match child b g with
      | .error err => .error err
      | .ok v => .ok (term.1*v,term.2+1)) (1,0) groups with
    | .error err => .error err
    | .ok term => .ok ⟨total.value+term.1,total.calls+term.2,total.adds+1,total.muls+term.2⟩)
    ⟨0,0,0,0⟩ rows

private theorem group_fold {G A : Type*} [CommSemiring A] (xs : List G)
    (f : G → A) (v : A) (c : ℕ) :
    xs.foldl (fun (p : A × ℕ) x => (p.1*f x,p.2+1)) (v,c) =
    (xs.foldl (fun t x => t*f x) v, c+xs.length) := by
  induction xs generalizing v c with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_comm,Nat.add_left_comm]

theorem runPoint_success {A ε : Type*} [CommSemiring A] {n g : ℕ}
    (child : Fin n → Fin g → Except ε A) (spec : Fin n → Fin g → A)
    (sound : ∀ p k v, child p k = .ok v → v=spec p k)
    (out : Counters A) (success : runPoint (List.finRange n) (List.finRange g) child = .ok out) :
    out.value = DirectedLayout.Layout.accumulate spec ∧
    out.calls=n*g ∧ out.adds=n ∧ out.muls=n*g := by
  let val := fun p => (List.finRange g).foldl (fun (t : A) k => t*spec p k) 1
  let add := fun (s : Counters A) p =>
    Counters.mk (s.value + val p) (s.calls+g) (s.adds+1) (s.muls+g)
  unfold runPoint at success
  have eq := visitList_ok _ add (by
    intro s p b hb
    split at hb
    · contradiction
    · rename_i v hv
      have result := visitList_ok _ (fun (t : A × ℕ) k => (t.1*spec p k,t.2+1)) (by
        intro t k x hx
        split at hx
        · contradiction
        · rename_i v' hv'
          simpa [sound p k v' hv'] using hx.symm) _ _ _ hv
      rw [group_fold] at result
      simp only [List.length_finRange,zero_add] at result
      subst v
      exact Except.ok.inj hb.symm) _ _ _ success
  have stats (xs : List (Fin n)) (s : Counters A) :
      xs.foldl add s = ⟨xs.foldl (fun t p => t+val p) s.value,
        s.calls+xs.length*g,s.adds+xs.length,s.muls+xs.length*g⟩ := by
    induction xs generalizing s with
    | nil => cases s; simp
    | cons p xs ih =>
      simp only [List.foldl_cons,ih,List.length_cons,add,Nat.succ_mul]
      congr 1 <;> omega
  rw [stats] at eq
  subst out
  simp [DirectedLayout.Layout.accumulate,val]
end ModeCount.SourcePointRun
