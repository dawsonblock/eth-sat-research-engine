import ModeCount.TannerChecks
import ModeCount.TannerBias
import Mathlib.Data.Nat.Choose.Bounds

namespace ModeCount.TannerLocal
open TannerChecks TannerWalsh Finset
open scoped Classical
noncomputable section
variable {c d : ℕ}

def ones (x : Word d) : Ports d := univ.filter (fun j => x j=true)
def bitsOf (v : Ports d) : Word d := fun j => decide (j∈v)

private theorem dot (v : Ports d) (x : Word d) :
    chi (bitsOf v) x=(-1:ℤ)^(v∩ones x).card := by
  have form (j : Fin d) : sign (bitsOf v j) (x j)=if j∈v∩ones x then -1 else 1 := by
    simp [sign,bitsOf,ones]
  simp only [chi,form]
  rw [←prod_filter]
  have eq : univ.filter (fun j => j∈v∩ones x)=v∩ones x := by ext; simp
  rw [eq,prod_const]

private theorem half (v : Ports d) (nz : v.Nonempty) :
    ∑ x : Word d,(if Even (v∩ones x).card then (2:ℤ) else 0)=2^d := by
  have nonzero : bitsOf v ≠ zero d := by
    obtain ⟨j,hj⟩ := nz
    intro h
    simpa [bitsOf,zero,hj] using congrFun h j
  have term (x : Word d) : (if Even (v∩ones x).card then (2:ℤ) else 0)=1+chi (bitsOf v) x := by
    rw [dot]
    by_cases e : Even (v∩ones x).card
    · simp [e,e.neg_one_pow]
    · simp [e,(Nat.not_even_iff_odd.mp e).neg_one_pow]
  simp [term,sum_add_distrib,TannerBias.mean_zero _ nonzero,Word]

private theorem across (v : Ports d) (nz : v.Nonempty) :
    ∑ a : Fin c → Word d, (if ∀ r, Even (v∩ones (a r)).card then (2:ℤ)^c else 0)=(2^d)^c := by
  let term := fun x : Word d => if Even (v∩ones x).card then (2:ℤ) else 0
  have all (a : Fin c → Word d) :
      (if ∀ r, Even (v∩ones (a r)).card then (2:ℤ)^c else 0)=∏ r,term (a r) := by
    by_cases h : ∀ r, Even (v∩ones (a r)).card
    · simp [h,term]
    · rw [if_neg h]
      obtain ⟨r,hr⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ r) (show term (a r)=0 by simp [term,hr])).symm
  simp_rw [all]
  rw [←Fintype.prod_sum (f:=fun (_ : Fin c) (x : Word d) => term x)]
  simp [term,half v nz]

def light (d h : ℕ) := (univ : Finset (Ports d)).filter (fun v => v.Nonempty ∧ v.card≤h)

private theorem light_count {mu h : ℕ} (hd : 0<d) (room : d<2^mu) :
    (light d h).card ≤ 2^((mu+1)*h) := by
  have sub : light d h ⊆ (range (h+1)).biUnion (fun j => (univ : Ports d).powersetCard j) := by
    intro v hv
    exact mem_biUnion.mpr ⟨v.card,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hv).2.2),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have per (j : ℕ) (hj : j∈range (h+1)) : ((univ : Ports d).powersetCard j).card ≤ d^h := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hd (by simpa using hj))
  have sum := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum per))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at sum
  have power := Nat.mul_le_mul (show h+1 ≤ 2^h from Nat.lt_two_pow_self) (Nat.pow_le_pow_left room.le h)
  apply sum.trans (power.trans_eq _)
  rw [←mul_pow,←pow_succ',pow_mul]

theorem exists_local {B mu d c : ℕ} (hB : 0<B) (hmu : 0 < mu) (hd : 0<d)
    (room : d<2^mu) (checks : d≤8*B*c) : ∃ rows : Fin c → Ports d,validLocal d (100*B*mu) rows := by
  let L := 100*B*mu
  let h := (d-1)/L
  have pos : 0<L := by dsimp [L]; positivity
  have small : (mu+1)*h<c := by
    have bound : L*h ≤ d-1 := by simpa [h,Nat.mul_comm] using Nat.div_mul_le_self (d-1) L
    by_contra! bad
    have large := Nat.mul_le_mul_left (8*B) bad
    have mon := Nat.mul_le_mul_left (B*h) hmu
    dsimp [L] at bound
    have pred : d-1<d := by omega
    simp only [Nat.mul_one] at mon
    nlinarith only [pred,bound,checks,large,mon,Nat.zero_le (B*mu*h)]
  have few : (light d h).card < 2^c :=
    (light_count hd room).trans_lt (Nat.pow_lt_pow_right (by decide) small)
  by_contra! fail
  let charge (v : Ports d) (a : Fin c → Word d) : ℤ :=
    if ∀ r, Even (v∩ones (a r)).card then 2^c else 0
  have point (a : Fin c → Word d) : (2:ℤ)^c ≤ ∑ v∈light d h,charge v a := by
    have broken := fail (fun r => ones (a r))
    simp only [validLocal,not_forall,not_exists,not_not] at broken
    obtain ⟨v,hv,low,ok⟩ := broken
    have mem : v∈light d h := mem_filter.mpr ⟨mem_univ _,hv,low⟩
    exact (show (2:ℤ)^c=charge v a by simp [charge,ok]).trans_le (single_le_sum
      (f:=fun v => charge v a) (by intro v _; unfold charge; split <;> positivity) mem)
  have total := sum_le_sum (s:=univ) (fun a _ => point a)
  rw [sum_comm] at total
  have one (v : Ports d) (mem : v∈light d h) : ∑ a : Fin c → Word d,charge v a=(2^d)^c :=
    across v (mem_filter.mp mem).2.1
  rw [sum_congr rfl one] at total
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Word,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat] at total
  have strict := mul_lt_mul_of_pos_right (show ((light d h).card:ℤ)<2^c by exact_mod_cast few)
    (by positivity : (0:ℤ)<(2^d)^c)
  linarith only [strict,total]

end
end ModeCount.TannerLocal
