import ModeCount.TannerDistance

namespace ModeCount.TannerWalsh
open Finset
open scoped Classical

abbrev Word (l : ℕ) := Fin l → Bool
variable {l d : ℕ}

def xor (x y : Word l) : Word l := fun i => x i ^^ y i
def zero (l : ℕ) : Word l := fun _ => false
def sign (b x : Bool) : ℤ := if b && x then -1 else 1
def chi (b x : Word l) : ℤ := ∏ i,sign (b i) (x i)
def coeff (U : Finset (Word l)) (b : Word l) : ℤ := ∑ x ∈ U,chi b x
def eigen (s : Fin d → Word l) (b : Word l) : ℤ := ∑ j,chi b (s j)
def edges (s : Fin d → Word l) (U V : Finset (Word l)) :=
  (univ : Finset (Word l × Fin d)).filter fun e => e.1∈U ∧ xor e.1 (s e.2)∈V

theorem xor_twice (x y : Word l) : xor (xor x y) y=x := by
  funext i
  simp [xor]

theorem translate (b x y : Word l) : chi b (xor x y) = chi b x * chi b y := by
  unfold chi
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change sign (b i) (x i ^^ y i)=_
  cases b i <;> cases x i <;> cases y i <;> decide

/-- Orthogonality on the exact Boolean cube, including the zero-dimensional cube. -/
theorem orthogonal (x y : Word l) :
    ∑ b : Word l,chi b x * chi b y = if x=y then (2:ℤ)^l else 0 := by
  have factor : ∑ b : Word l,chi b x * chi b y =
      ∏ i, ∑ v : Bool, sign v (x i)*sign v (y i) := by
    simp only [chi,←prod_mul_distrib]
    exact (Fintype.prod_sum (f:=fun (i : Fin l) (v : Bool) => sign v (x i)*sign v (y i))).symm
  rw [factor]
  have each (i : Fin l) : ∑ v : Bool, sign v (x i)*sign v (y i) =
      if x i=y i then 2 else 0 := by
    rw [Fintype.sum_bool]
    cases x i <;> cases y i <;> decide
  simp only [each]
  by_cases eq : x=y
  · simp [eq]
  · rw [if_neg eq]
    obtain ⟨i,hi⟩ : ∃ i,x i≠y i := by simpa [funext_iff] using eq
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem parseval (U : Finset (Word l)) :
    ∑ b : Word l,(coeff U b)^2 = (2:ℤ)^l*U.card := by
  have one (b : Word l) : (coeff U b)^2 = ∑ x∈U,∑ y∈U,chi b x*chi b y := by
    simp [coeff,pow_two,sum_mul,mul_sum,mul_comm]
  simp only [one]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=U),orthogonal]
  simp [mul_comm]

private theorem hit_sum (s : Fin d → Word l) (U V : Finset (Word l)) :
    ∑ x∈U,∑ j : Fin d,∑ y∈V, (if xor x (s j)=y then (1:ℤ) else 0) =
      (edges s U V).card := by
  simp only [edges,card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,Nat.cast_zero,
    Fintype.sum_prod_type]
  have expand (f : Word l → ℤ) : ∑ x∈U,f x = ∑ x,if x∈U then f x else 0 := by
    rw [←sum_filter]; simp
  rw [expand]
  apply sum_congr rfl
  intro x _
  by_cases hx : x∈U <;> simp [hx,eq_comm]

/-- Expanding the three integer Walsh transforms counts ports with multiplicity. -/
theorem edge_identity (s : Fin d → Word l) (U V : Finset (Word l)) :
    ∑ b,coeff U b*coeff V b*eigen s b = (2:ℤ)^l*(edges s U V).card := by
  have one (b : Word l) : coeff U b*coeff V b*eigen s b =
      ∑ x∈U,∑ j : Fin d,∑ y∈V,chi b (xor x (s j))*chi b y := by
    simp_rw [translate,←mul_sum,←sum_mul]
    unfold coeff eigen
    simp_rw [←mul_sum,←sum_mul]
    ring
  simp only [one]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun b j => ∑ y∈V, chi b (xor _ (s j))*chi b y)]
  simp_rw [sum_comm (s:=univ) (t:=V),orthogonal]
  have swap (x : Word l) : ∑ y∈V,∑ j, (if xor x (s j)=y then (2:ℤ)^l else 0) =
       (2:ℤ)^l * ∑ j,∑ y∈V,if xor x (s j)=y then (1:ℤ) else 0 := by
    rw [sum_comm]
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [←hit_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  first | exact swap x | simp only [mul_sum,mul_ite,mul_one,mul_zero]

def Biased (s : Fin d → Word l) (L : ℕ) :=
  ∀ b, b≠zero l → (2*L:ℤ)*|eigen s b| ≤ d

/-- Integer cut estimate consumed by the shortened-code theorem. -/
theorem mixing (s : Fin d → Word l) (L : ℕ) (bias : Biased s L)
    (U V : Finset (Word l)) :
    2*L*2^l*(edges s U V).card ≤ 2*L*d*U.card*V.card + d*2^l*max U.card V.card := by
  let A := coeff U
  let B := coeff V
  let w := eigen s
  let nz := (univ : Finset (Word l)).erase (zero l)
  have term (b : Word l) (hb : b∈nz) :
      2*((2*L:ℤ)*(A b*B b*w b)) ≤ (d:ℤ)*((A b)^2+(B b)^2) := by
    have bound := bias b (mem_erase.mp hb).1
    change (2*L:ℤ)*|w b| ≤ d at bound
    have ab := abs_mul (A b) (B b)
    have squares : 2 * |A b| * |B b| ≤ (A b)^2+(B b)^2 := by
      nlinarith [sq_nonneg (|A b|-|B b|),sq_abs (A b),sq_abs (B b)]
    have step := mul_le_mul_of_nonneg_left (le_abs_self (A b*B b*w b)) (by positivity : (0:ℤ)≤2*(2*L))
    rw [abs_mul,abs_mul] at step
    have p := mul_le_mul_of_nonneg_left bound (by positivity : (0:ℤ)≤2 * |A b| * |B b|)
    have q := mul_le_mul_of_nonneg_left squares (by positivity : (0:ℤ)≤d)
    linarith only [step,p,q]
  have localSum := sum_le_sum term
  simp only [←mul_sum,sum_add_distrib] at localSum
  have en (S : Finset (Word l)) : ∑ b∈nz,(coeff S b)^2 ≤ (2:ℤ)^l*S.card := by
    rw [←parseval]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have total := sum_erase_add (s:=univ) (fun b => A b*B b*w b) (mem_univ (zero l))
  have atZero (S : Finset (Word l)) : coeff S (zero l)=S.card := by simp [coeff,chi,zero,sign]
  have wz : eigen s (zero l)=d := by simp [eigen,chi,zero,sign]
  change (∑ b∈nz,A b*B b*w b) + _ = _ at total
  simp only [A,B,w,atZero,wz,edge_identity] at total
  have both := mul_le_mul_of_nonneg_left (add_le_add (en U) (en V)) (by positivity : (0:ℤ)≤d)
  have cardBound : (U.card:ℤ) + V.card ≤ 2*(max U.card V.card : ℕ) := by
    exact_mod_cast (show U.card+V.card≤2*max U.card V.card by omega)
  have mx := mul_le_mul_of_nonneg_left cardBound (by positivity : (0:ℤ)≤d*2^l)
  dsimp only [A,B,w] at localSum
  zify
  push_cast at mx
  nlinarith only [localSum,both,mx,congrArg (fun z : ℤ => 2*(2*L)*z) total]

end ModeCount.TannerWalsh
