import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace ModeCount.DIMACSBody

def legal (n : ℕ) (lit : ℤ) : Prop := lit ≠ 0 ∧ lit.natAbs ≤ n
instance (n : ℕ) (lit : ℤ) : Decidable (legal n lit) := inferInstanceAs (Decidable (_ ∧ _))

def encode (rows : List (List ℤ)) : List ℤ := rows.flatMap (fun clause => clause ++ [0])

/-- Zero terminates a clause, independently of line boundaries. The remaining
header count bounds completed clauses. The accumulator is in reverse order. -/
def scan (n : ℕ) (remaining : ℕ) (rev : List ℤ) : List ℤ → Option (List (List ℤ))
  | [] => if rev=[] ∧ remaining=0 then some [] else none
  | z :: rest =>
    if z=0 then
      match remaining with
      | 0 => none
      | k+1 => (scan n k [] rest).map (rev.reverse :: ·)
    else if z.natAbs ≤ n then scan n remaining (z::rev) rest else none

def valid (n : ℕ) (rows : List (List ℤ)) := ∀ c∈rows, ∀ z∈c, legal n z

theorem sound (n : ℕ) (remaining : ℕ) (rev input : List ℤ) (rows : List (List ℤ))
    (prior : ∀ z∈rev, legal n z) (ok : scan n remaining rev input=some rows) :
    rows.length=remaining ∧ valid n rows ∧ encode rows=rev.reverse++input := by
  induction input generalizing remaining rev rows with
  | nil =>
    simp only [scan] at ok
    split at ok <;> simp_all [valid,encode]
  | cons z rest ih =>
    by_cases zero : z=0
    · subst z
      cases remaining with
      | zero => simp [scan] at ok
      | succ k =>
        simp only [scan,ite_true] at ok
        cases h : scan n k [] rest with
        | none => simp [h] at ok
        | some tail =>
          simp [h] at ok
          subst rows
          obtain ⟨len,good,body⟩ := ih k [] tail (by simp) h
          simp only [List.reverse_nil,List.nil_append] at body
          refine ⟨by simp [len],?_,by simp [encode,List.append_assoc] at body ⊢; simpa [encode] using body⟩
          intro c hc w hw
          rcases List.mem_cons.mp hc with rfl | mem
          · exact prior w (List.mem_reverse.mp hw)
          · exact good c mem w hw
    · by_cases bound : z.natAbs≤n
      · simp [scan,zero,bound] at ok
        obtain ⟨len,good,body⟩ := ih remaining (z::rev) rows (by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | mem
          · exact ⟨zero,bound⟩
          · exact prior v mem) ok
        exact ⟨len,good,by simpa [List.reverse_cons,List.append_assoc] using body⟩
      · simp [scan,zero,bound] at ok

private theorem scan_clause (n k : ℕ) (cl rev tail : List ℤ) (ok : ∀ z∈cl, legal n z) :
    scan n k rev (cl++tail)=scan n k (cl.reverse++rev) tail := by
  induction cl generalizing rev with
  | nil => simp
  | cons z cl ih =>
    have h := ok z (by simp)
    simpa [scan,h.1,h.2,List.reverse_cons,List.append_assoc] using
      ih (z::rev) (fun v hv => ok v (by simp [hv]))

theorem complete (n : ℕ) (rows : List (List ℤ)) (ok : valid n rows) :
    scan n rows.length [] (encode rows)=some rows := by
  induction rows with
  | nil => simp [scan,encode]
  | cons c rest ih =>
    change scan n (rest.length+1) [] ((c++[0])++encode rest)=_
    rw [List.append_assoc,scan_clause n _ c [] _ (ok c (by simp))]
    simp [scan,ih (fun cl h => ok cl (by simp [h]))]

theorem parse_iff (n k : ℕ) (tokens : List ℤ) (rows : List (List ℤ)) :
    scan n k [] tokens=some rows ↔ rows.length=k ∧ valid n rows ∧ encode rows=tokens := by
  constructor
  · intro ok
    simpa using sound n k [] tokens rows (by simp) ok
  · rintro ⟨rfl,h,rfl⟩
    exact complete n rows h

end ModeCount.DIMACSBody
