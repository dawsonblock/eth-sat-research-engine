import ModeCount.BitCost

namespace ModeCount.NaturalKernel

inductive Op where | add | sub | mul | div | shr
deriving Repr, DecidableEq

def Op.apply (op : Op) (x y : ℕ) : ℕ :=
  match op with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .shr => x >>> y

inductive Expr (n : ℕ)
  | arg (index : Fin n)
  | lit (value : ℕ)
  | bin (op : Op) (left right : Expr n)

namespace Expr

def eval (env : Fin n → ℕ) : Expr n → ℕ
  | .arg j => env j
  | .lit k => k
  | .bin op l r => op.apply (eval env l) (eval env r)

/-- Counts all inputs, constants and operations of the straight-line kernel. -/
def nodes : Expr n → ℕ
  | .arg _ | .lit _ => 1
  | .bin _ l r => l.nodes + r.nodes + 1

/-- Width bound determined from the arguments before any arithmetic is run. -/
def width (env : Fin n → ℕ) : Expr n → ℕ
  | .arg j => (env j).size
  | .lit k => k.size
  | .bin _ l r => l.width env + r.width env + 1

private theorem op_width (op : Op) (x y a b : ℕ) (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (op.apply x y).size ≤ a+b+1 := by
  have small : x.size ≤ a+b+1 := by omega
  cases op with
  | add => exact (size_add_le x y).trans (by omega)
  | sub => exact (Nat.size_le_size (Nat.sub_le x y)).trans small
  | div => exact (Nat.size_le_size (Nat.div_le_self x y)).trans small
  | shr =>
      change (x >>> y).size ≤ _
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.size_le_size (Nat.div_le_self _ _)).trans small
  | mul =>
      apply Nat.size_le.mpr
      have ex := (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hx)
      have ey := (Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hy)
      change x*y < _
      calc x*y < 2^a * 2^b := Nat.mul_lt_mul_of_lt_of_lt ex ey
           _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem eval_width (env : Fin n → ℕ) (e : Expr n) : (e.eval env).size ≤ e.width env := by
  induction e with
  | arg | lit => exact le_rfl
  | bin op l r hl hr => exact op_width op _ _ _ _ hl hr

/-- A schoolbook arithmetic charge on the actual operand widths. The factor
8 budgets scans, additions and the multiply/divide inner bit loops. This is
an explicit abstract machine cost, independent of Python object overhead. -/
def bitWork (env : Fin n → ℕ) : Expr n → ℕ
  | .arg j => (env j).size+1
  | .lit k => k.size+1
  | .bin _ l r => bitWork env l + bitWork env r +
      8*((l.eval env).size+(r.eval env).size+1)^2

/-- Live operand/scratch bits in left-to-right evaluation. The left result
remains live while evaluating the right expression. -/
def liveBits (env : Fin n → ℕ) : Expr n → ℕ
  | .arg j => (env j).size+1
  | .lit k => k.size+1
  | .bin _ l r => max (liveBits env l)
      (max ((l.eval env).size + liveBits env r) (8*((l.eval env).size+(r.eval env).size+1)))

theorem kernel_cost (env : Fin n → ℕ) (e : Expr n) :
    e.bitWork env ≤ e.nodes * (8*(e.width env+1)^2) ∧
    e.liveBits env ≤ 8*(e.width env+1) := by
  have leaf (b : ℕ) : b+1 ≤ 8*(b+1)^2 ∧ b+1 ≤ 8*(b+1) := by
    constructor <;> nlinarith [Nat.zero_le (b*b)]
  induction e with
  | arg j => simpa only [bitWork,liveBits,nodes,width,Nat.one_mul] using leaf (env j).size
  | lit k => simpa only [bitWork,liveBits,nodes,width,Nat.one_mul] using leaf k.size
  | bin op l r il ir =>
    have hl := eval_width env l
    have hr := eval_width env r
    let W := l.width env+r.width env+2
    have upgrade (v n : ℕ) (h : v≤W) : n*(8*v^2) ≤ n*(8*W^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    have left := il.1.trans (upgrade _ _ (by dsimp [W]; omega))
    have right := ir.1.trans (upgrade _ _ (by dsimp [W]; omega))
    have charge : 8*((l.eval env).size+(r.eval env).size+1)^2 ≤ 8*W^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [W]; omega) 2)
    constructor
    · change _+_+_ ≤ (l.nodes+r.nodes+1)*(8*W^2)
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    · simp only [liveBits,width,max_le_iff]
      obtain ⟨_,ll⟩ := il
      obtain ⟨_,rr⟩ := ir
      omega

end Expr
end ModeCount.NaturalKernel
