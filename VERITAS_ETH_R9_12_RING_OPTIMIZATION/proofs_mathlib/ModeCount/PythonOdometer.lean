import ModeCount.Odometer
import ModeCount.PythonModeExpressions

namespace ModeCount.PythonOdometer
open Odometer NaturalKernel

private def env (u w b : ℕ) : Fin 3 → ℕ := ![u,w,b]

/-- The translated operations inside the right-to-left Python for loop.
The recursive suffix scan returns the residual prefix weight on a carry. -/
def runScan : List ℕ → ℕ → List ℕ → ℕ → ScanResult
  | w::ws,p,b::bs,used =>
    match runScan ws p bs used with
    | .emit ys u => .emit (b::ys) u
    | .carry u =>
      if IteratorSource.test.eval (env u w b)<p then
        let newDigit := b + IteratorSource.digit.eval (env u w b)
        .emit (newDigit :: List.replicate ws.length 0)
          (u + IteratorSource.advance.eval (env u w newDigit))
      else .carry (u - IteratorSource.clear.eval (env u w b))
  | _,_,_,used => .carry used

theorem runScan_eq (ws bs : List ℕ) (p u : ℕ) :
    runScan ws p bs u = scan ws p bs u := by
  induction ws generalizing bs with
  | nil => rfl
  | cons w ws ih =>
    cases bs with
    | nil => rfl
    | cons b bs => rw [runScan,scan,ih]; rfl

def step (ws : List ℕ) (p : ℕ) (s : List ℕ × ℕ) : Option (List ℕ × ℕ) :=
  match runScan ws p s.1 s.2 with
  | .carry _ => none
  | .emit ys u => some (ys,u)

def slotWeight (index channels first : ℕ) :=
  IteratorSource.index.eval (env index channels first)

theorem slotWeight_eq (j c f : ℕ) : slotWeight j c f = j/c+f := rfl

/-- Numbering used by Domain: a full layer of channels per exponent. -/
def weights (channels first p : ℕ) : List ℕ :=
  (List.range (channels*(p-first))).map (fun j => slotWeight j channels first)

theorem slots_positive (channels first p : ℕ) (hf : 0<first) :
    ∀ w∈weights channels first p,0<w := by
  intro w h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  rw [slotWeight_eq]; exact Nat.add_pos_right _ hf

/-- Complete emitted state sequence, including the final for-else return.
The emitted prefix weight is the true exact sum at every suspension. -/
theorem stream (ws : List ℕ) (pos : ∀ w∈ws,0<w) (p : ℕ) (hp : 0<p) :
    Walk (step ws p) (some (List.replicate ws.length 0,0))
      ((enum ws p).map (fun ds => (ds,wsum ws ds))) none := by
  let f := fun ds => (ds,wsum ws ds)
  have walk := walk_map (next ws p) (step ws p) f (enum ws p) _ _ none
    (exact_stream ws pos p hp) (by
      intro x hx
      obtain ⟨hlen,hfit⟩ := (mem_enum pos).1 hx
      have h := scan_correct ws x p 0 hlen.symm hfit
      simp only [Nat.zero_add] at h
      dsimp [step,f]
      rw [runScan_eq,h]
      cases next ws p x <;> rfl)
  simpa [link,f,zero_weight] using walk

/-- Python's subtraction after clearing the suffix is ordinary nonnegative
subtraction even though Python integers are signed. -/
theorem clear_exact (base w b : ℕ) :
    b*w ≤ base+w*b ∧ base+w*b-b*w=base := by rw [Nat.mul_comm b w]; omega

/-- One budget tick at yield plus one per examined digit. A yielded tuple also
copies the K references. Charge both, including the last, exhausting scan. -/
def probes : List ℕ → ℕ → List ℕ → ℕ → ℕ
  | w::ws,p,b::bs,u =>
    probes ws p bs u + (match runScan ws p bs u with | .emit _ _ => 0 | .carry _ => 1)
  | _,_,_,_ => 0

theorem probes_bound (ws bs : List ℕ) (p u : ℕ) : probes ws p bs u ≤ ws.length := by
  induction ws generalizing bs with
  | nil => simp [probes]
  | cons w ws ih =>
    cases bs with
    | nil => simp [probes]
    | cons b bs =>
      rw [probes,List.length_cons]
      have h := ih bs
      cases runScan ws p bs u <;> simp only [Nat.add_zero] <;> omega

theorem scan_copy_bound (ws : List ℕ) (p : ℕ) :
    ((enum ws p).map (fun bs => 1 + probes ws p bs (wsum ws bs) + ws.length)).sum ≤
      (enum ws p).length * (2*ws.length+1) := by
  generalize enum ws p = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := probes_bound ws x p (wsum ws x)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul xs.length (2*ws.length+1)]
    omega

end ModeCount.PythonOdometer
