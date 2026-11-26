import ModeCount.FieldKernelCost
import ModeCount.FieldSearchExpressions

namespace ModeCount.FieldSearchCost
open BinaryPolynomial FieldKernelCost FieldSourceExpr

/-- Sequential work adds. Values kept by a caller count toward peak space
while the nested arithmetic loop is active. -/
structure Usage where
  work : ℕ
  live : ℕ

def kernel (v : Cost) : Usage := ⟨v.bitCharge,v.peakSlots⟩

def seq (keep : ℕ) (v next : Usage) : Usage :=
  ⟨v.work+next.work,max (keep+v.live) next.live⟩

def scalar (work live : ℕ) : Usage := ⟨work,live⟩

def gcdUse : ℕ → ℕ → ℕ → Usage
  | 0,a,b => kernel (stop (max a.size b.size))
  | k+1,a,b => if b=0 then kernel (stop (max a.size b.size)) else
      seq (a.size+b.size) (kernel (remCost b a.size a))
        (seq 0 (kernel (stop (max a.size b.size))) (gcdUse k b (remainder a b)))

theorem gcd_cost (k a b W : ℕ) (ha : a.size ≤ W) (hb : b.size ≤ W) :
    (gcdUse k a b).work ≤ (k+1)*((W+2)*(12*(W+1))) ∧
    (gcdUse k a b).live ≤ 16*(W+1) := by
  have sw : 12*(max a.size b.size+1) ≤ 12*(W+1) := by omega
  have single : 12*(W+1) ≤ (W+2)*(12*(W+1)) := Nat.le_mul_of_pos_left _ (by omega)
  induction k generalizing a b with
  | zero => simpa [gcdUse,kernel,stop,tick] using And.intro (sw.trans single) (by omega : 12*(max a.size b.size+1) ≤ 16*(W+1))
  | succ k ih =>
    rw [gcdUse]
    split
    · simp [stop,kernel,tick]
      exact ⟨(sw.trans single).trans (Nat.le_mul_of_pos_left _ (by omega)),by omega⟩
    · rename_i nz
      have reduced := ((remainder_spec a b nz).2.le.trans hb)
      have nested := ih b (remainder a b) hb reduced (by omega)
      obtain ⟨_,work,live⟩ := remainder_cost b a.size a W nz ha hb
      have one : (a.size+1)*(12*(W+1))+12*(W+1) ≤ (W+2)*(12*(W+1)) := by
        rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      simp only [seq,kernel,stop,tick,Nat.add_zero,zero_add,max_zero,max_le_iff]
      rw [Nat.succ_mul (k+1)]
      constructor
      · omega
      · omega

def squareUse (y f : ℕ) : Usage :=
  let z := productSteps y.size y y 0
  let product := productCost y.size y y 0
  let red := remCost f z.size z
  ⟨product.bitCharge+red.bitCharge,f.size+max product.peakSlots red.peakSlots⟩

/-- A full guard is charged even when a short-circuit saves its gcd. Width
squared covers the schoolbook integer quotient and remainder of d by k. -/
def stage (f d x y k : ℕ) : Usage :=
  let z := square y f
  let guard := gcdUse f.size (z ^^^ x) f
  let mul := squareUse y f
  let w := max (max f.size d.size) k.size + 1
  ⟨12*w*w + mul.work + guard.work, 8*w + max mul.live guard.live⟩

private theorem size_self (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

def stageWork (d : ℕ) :=
  12*(d+2)^2 + (3*d+3)*(12*(2*d+2)) + (d+2)*((d+3)*(12*(d+2)))

def stageSpace (d : ℕ) := 8*(d+2) + max (d+1+12*(2*d+2)) (16*(d+2))

theorem stage_cost (f d x y k : ℕ) (hf : f ≠ 0) (deg : f.size=d+1)
    (hx : x.size ≤ d) (hy : y.size ≤ d) (hk : k ≤ d) :
    (stage f d x y k).work ≤ stageWork d ∧ (stage f d x y k).live ≤ stageSpace d := by
  let z := square y f
  have hred := (remainder_spec (productSteps y.size y y 0) f hf).2
  have hz : z.size ≤ d := by change (remainder _ f).size ≤ d; omega
  have xor : (z ^^^ x).size ≤ d := Nat.size_le.mpr (Nat.xor_lt_two_pow (Nat.size_le.mp hz) (Nat.size_le.mp hx))
  have g := gcd_cost f.size (z ^^^ x) f (d+1) (by omega) (by omega)
  have gcdW : (gcdUse f.size (z ^^^ x) f).work ≤
      (d+2)*((d+3)*(12*(d+2))) := g.1.trans_eq (by rw [deg])
  have gcdS : (gcdUse f.size (z ^^^ x) f).live ≤ 16*(d+2) := g.2
  have mulBounds := mulMod_cost y y f d hf hy hy (by omega)
  let w := max (max f.size d.size) k.size + 1
  have width : w ≤ d+2 := by dsimp [w]; have := size_self d; have := size_self k; omega
  have dw : 12*w*w ≤ 12*(d+2)^2 := (Nat.mul_le_mul (Nat.mul_le_mul_left 12 width) width).trans_eq (by ring)
  constructor
  · exact Nat.add_le_add (Nat.add_le_add dw mulBounds.1) gcdW
  · exact Nat.add_le_add (Nat.mul_le_mul_left 8 width) (max_le_max mulBounds.2 gcdS)

end ModeCount.FieldSearchCost
