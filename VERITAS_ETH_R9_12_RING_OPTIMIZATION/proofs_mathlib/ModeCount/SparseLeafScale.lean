import ModeCount.TannerReduction

namespace ModeCount.SparseLeafScale
open Finset SparseParameter SparseTraversal TannerReduction
open scoped Classical
noncomputable section

/-- Uniform in the declared variable count. Constants may depend on k. -/
def Poly (f : ℕ → ℕ) := ∃ A e : ℕ,∀ n, f n≤A*(n.size+1)^e

private theorem constant (a : ℕ) : Poly (fun _ => a) := ⟨a,0,by simp⟩
private theorem logWidth : Poly (fun n => n.size) := ⟨1,1,by simp⟩
private theorem below {f g : ℕ → ℕ} (ok : Poly g) (le : ∀ n,f n≤g n) : Poly f := by
  obtain ⟨a,e,h⟩ := ok; exact ⟨a,e,fun n => (le n).trans (h n)⟩
private theorem plus {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n+g n) := by
  obtain ⟨A,a,fa⟩ := hf; obtain ⟨B,b,fb⟩ := hg
  refine ⟨A+B,max a b,fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((fa n).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
    ((fb n).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) (le_max_right ..))))
private theorem times {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f n*g n) := by
  obtain ⟨A,a,fa⟩ := hf; obtain ⟨B,b,fb⟩ := hg
  refine ⟨A*B,a+b,fun n => ?_⟩
  simpa [pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul (fa n) (fb n)
private theorem power {f} (hf : Poly f) (k : ℕ) : Poly (fun n => (f n)^k) := by
  obtain ⟨A,e,h⟩ := hf
  exact ⟨A^k,e*k,fun n => by simpa [mul_pow,pow_mul] using Nat.pow_le_pow_left (h n) k⟩
private theorem size_le (a : ℕ) : a.size≤a := Nat.size_le.mpr Nat.lt_two_pow_self

theorem occurrence_poly (k : ℕ) : Poly (fun n => occurrence n k) := by
  have den : Poly denominator := by
    apply below (plus logWidth (constant 1))
    intro n
    by_contra! h
    have test := (denominator_spec n).2.2 (n.size+1) (by omega) h
    have le := Nat.size_le_size (Nat.sub_le n 1)
    have sq := Nat.le_self_pow (by decide : 2≠0) (n.size+1)
    omega
  have sc : Poly (fun n => scale k (denominator n)) :=
    plus (plus (times (times (constant _) den) (constant _)) (constant _)) (constant 1)
  have pa : Poly (fun n => parameter n k) := by
    apply below (times (times (constant 16) sc) (plus sc (constant 1)))
    intro n
    have h := selected_bound k 1 (denominator n) (by decide)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (size_le _)))
  apply below (times (constant (2*k)) (power pa k))
  intro n
  have hm : 0<parameter n k := Nat.two_pow_pos _
  have each (j : ℕ) (hj : j∈range k) : (parameter n k)^j≤(parameter n k)^k :=
    Nat.pow_le_pow_right hm (Nat.le_of_lt (mem_range.mp hj))
  have le := Nat.mul_le_mul_left 2 (sum_le_sum each)
  simpa [occurrence,Nat.mul_assoc] using le

private theorem size_product (a b : ℕ) : (a*b).size≤a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

/-- A single envelope covers every candidate test and the source threshold
for leaving a variable free, before a heavy assignment is chosen. -/
def rowLimit (n k : ℕ) :=
  let B := occurrence n k
  let m := B*n
  (TannerProgram.budget m B + 320000*B^2*m.size^3)*(2*k)

def loadLimit (n k : ℕ) := (6*rowLimit n k+1)*(n.size+1)

theorem uniform (k : ℕ) : Poly (fun n => loadLimit n k) := by
  have b := occurrence_poly k
  have mu : Poly (fun n => (occurrence n k*n).size) := by
    apply below (plus b logWidth)
    intro n
    exact (size_product _ _).trans (Nat.add_le_add_right (size_le _) _)
  have budget := times (times (constant 20000) (power b 2)) (power mu 2)
  have degree := times (times (constant 320000) (power b 2)) (power mu 3)
  have row : Poly (fun n => rowLimit n k) := times (plus budget degree) (constant _)
  exact times (plus (times (constant 6) row) (constant 1)) (plus logWidth (constant 1))

theorem row_cap {n k m : ℕ} (hm : m≤occurrence n k*n) :
    max (TannerProgram.budget m (occurrence n k)) (TannerSearch.degree m (occurrence n k))*(2*k) ≤ rowLimit n k := by
  let B := occurrence n k
  have w := Nat.size_le_size hm
  apply Nat.mul_le_mul_right
  apply max_le
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 2)).trans (Nat.le_add_right ..)
  · exact (min_le_right ..).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 3)).trans (Nat.le_add_left ..))

end
end ModeCount.SparseLeafScale
