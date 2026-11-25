import ModeCount.Partition

namespace ModeCount.Odometer

/-- The finite stream from a state, including its exit transition. -/
def Walk (step : α → Option α) : Option α → List α → Option α → Prop
  | start, [], stop => start=stop
  | start, x::xs, stop => start=some x ∧ Walk step (step x) xs stop

private theorem walk_append (step : α → Option α) (xs ys : List α) (a b c : Option α)
    (h : Walk step a xs b) (j : Walk step b ys c) : Walk step a (xs++ys) c := by
  induction xs generalizing a with
  | nil => change a=b at h; simpa [h] using j
  | cons x xs ih => exact ⟨h.1,ih _ h.2⟩

def link (f : α → β) (stop : Option β) : Option α → Option β
  | none => stop
  | some x => some (f x)

theorem walk_map (s : α → Option α) (v : β → Option β) (f : α → β)
    (xs : List α) (start stop : Option α) (after : Option β)
    (walk : Walk s start xs stop) (comm : ∀ x∈xs,v (f x)=link f after (s x)) :
    Walk v (link f after start) (xs.map f) (link f after stop) := by
  induction xs generalizing start with
  | nil => change start=stop at walk; simp [Walk,walk]
  | cons x xs ih =>
    obtain ⟨eq,rest⟩ := walk
    subst start
    refine ⟨rfl,?_⟩
    rw [comm x (by simp)]
    exact ih _ rest (fun y hy => comm y (by simp [hy]))

/-- Successor in a suffix with remaining precision r. The last digit
varies fastest. None means that the caller must carry to the previous digit. -/
def next : List ℕ → ℕ → List ℕ → Option (List ℕ)
  | w::ws,r,b::bs =>
    match next ws (r-w*b) bs with
    | some ys => some (b::ys)
    | none => if w*(b+1)<r then some ((b+1)::List.replicate ws.length 0) else none
  | _,_,_ => none

theorem exact_stream (ws : List ℕ) (pos : ∀ w∈ws,0<w) (r : ℕ) (hr : 0<r) :
    Walk (next ws r) (some (List.replicate ws.length 0)) (enum ws r) none := by
  induction ws generalizing r with
  | nil => simp [Walk,enum,next,hr]
  | cons w ws ih =>
    have hw := pos w (by simp)
    have tailPos := fun v (hv : v∈ws) => pos v (by simp [hv])
    let zero := List.replicate ws.length 0
    let block := fun b => (enum ws (r-w*b)).map (b::·)
    let state := fun b n : ℕ => if n=0 then none else some (b::zero)
    have chunks (n b : ℕ) (endAt : b+n=feasible w r) :
        Walk (next (w::ws) r) (state b n) ((List.range' b n).flatMap block) none := by
      induction n generalizing b with
      | zero => rfl
      | succ n hn =>
        have hb : b<feasible w r := by omega
        have fits := (lt_feasible_iff hw).mp hb
        have advance : (w*(b+1)<r) ↔ n≠0 := by rw [←lt_feasible_iff hw]; omega
        have suffix := ih tailPos (r-w*b) (by omega)
        have first := walk_map (next ws (r-w*b)) (next (w::ws) r) (b::·) _ _ _
          (state (b+1) n) suffix (by
            intro x _
            rw [next]
            cases h : next ws (r-w*b) x with
            | some ys => rfl
            | none => by_cases hz : n=0 <;> simp [link,state,zero,advance,hz])
        simp only [List.range'_succ,List.flatMap_cons]
        exact walk_append _ _ _ _ _ _ first (hn (b+1) (by omega))
    have nonzero : 0<feasible w r := (lt_feasible_iff hw (b:=0)).mpr (by simpa)
    simpa [enum,List.range_eq_range',state,block,zero,nonzero.ne',List.replicate_succ] using
      chunks (feasible w r) 0 (by omega)

inductive ScanResult
  | carry (used : ℕ)
  | emit (digits : List ℕ) (used : ℕ)
  deriving DecidableEq, Repr

/-- Process the suffix before the head, exactly the right-to-left scan. On a
carry its suffix has been cleared and the residual running weight is returned. -/
def scan : List ℕ → ℕ → List ℕ → ℕ → ScanResult
  | w::ws,p,b::bs,used =>
    match scan ws p bs used with
    | .emit ys u => .emit (b::ys) u
    | .carry u =>
      if u+w<p then .emit ((b+1)::List.replicate ws.length 0) (u+w)
      else .carry (u-b*w)
  | _,_,_,used => .carry used

theorem zero_weight (ws : List ℕ) : wsum ws (List.replicate ws.length 0)=0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.replicate_succ,wsum,ih]

/-- A cleared suffix leaves the prefix weight untouched. A successful scan
returns the exact weight of the next vector and reestablishes the loop invariant. -/
theorem scan_correct (ws bs : List ℕ) (r base : ℕ) (len : ws.length=bs.length)
    (fit : wsum ws bs<r) :
    scan ws (base+r) bs (base+wsum ws bs) =
    match next ws r bs with
    | some ys => .emit ys (base+wsum ws ys)
    | none => .carry base := by
  induction ws generalizing bs r base with
  | nil => cases bs <;> simp_all [scan,next,wsum]
  | cons w ws ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      change w*b+wsum ws bs<r at fit
      have small : w*b≤r := by omega
      have h := ih bs (r-w*b) (base+w*b) (by simpa using len) (by omega)
      rw [show base+w*b+(r-w*b)=base+r by omega] at h
      simp only [wsum,Nat.add_assoc] at h ⊢
      simp only [scan,next,h]
      cases hn : next ws (r-w*b) bs with
      | some ys => simp [wsum,Nat.add_assoc]
      | none =>
        by_cases inc : w*b+w<r
        · have test : base+w*b+w<base+r := by simpa [Nat.mul_add,Nat.add_assoc] using inc
          simp [Nat.mul_add,inc,wsum,zero_weight,Nat.add_assoc]
        · have test : ¬base+w*b+w<base+r := by simpa [Nat.mul_add,Nat.add_assoc] using inc
          simp [Nat.mul_add,inc, Nat.mul_comm b w] <;> omega

end ModeCount.Odometer
