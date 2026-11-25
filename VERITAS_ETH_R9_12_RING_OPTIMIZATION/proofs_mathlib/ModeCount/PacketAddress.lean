import ModeCount.Packing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace ModeCount.PacketAddress
open Finset
open scoped Classical

/-- Low-order slot bits, with the same indexing as the Cauchy residue tiles. -/
noncomputable def bits (a : ℕ) : Fin (2^a) ≃ (Fin a → Bool) :=
  Equiv.ofBijective (fun n i => n.val.testBit i.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro n m he
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j<a
      · exact congrFun he ⟨j,hj⟩
      · have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hj)
        rw [Nat.testBit_eq_false_of_lt (n.isLt.trans_le h),Nat.testBit_eq_false_of_lt (m.isLt.trans_le h)]
    · simp)

abbrev Pair := Fin 64 × Fin 64

/-- Exchange the orientation bit with the class-copy bit in an unequal
coordinate. Equal symbols use the copy bit as their slot bit. -/
def exchange : Pair × Bool → Pair × Bool
  | ((x,y),b) =>
    if x=y then ((x,y),b)
    else ((if b then (max x y,min x y) else (min x y,max x y)),decide (y<x))

theorem exchange_twice (v : Pair × Bool) : exchange (exchange v) = v := by
  obtain ⟨⟨x,y⟩,b⟩ := v
  rcases lt_trichotomy x y with h|h|h
  · cases b <;> simp [exchange,h.ne,h.ne',h,not_lt_of_ge h.le,min_eq_left h.le,max_eq_right h.le,
      min_eq_right h.le,max_eq_left h.le]
  · subst y; simp [exchange]
  · cases b <;> simp [exchange,h.ne,h.ne',h,not_lt_of_ge h.le,min_eq_left h.le,max_eq_right h.le,
      min_eq_right h.le,max_eq_left h.le]

/-- With a common packet key, different row and column symbols require equal
orientation bits. This also covers the equal-symbol copy coordinates. -/
theorem orientation (x y v w : Fin 64) (b d : Bool)
    (hk : (exchange ((x,y),b)).1 = (exchange ((v,w),d)).1) (hne : x≠w) :
    (exchange ((x,y),b)).2 = (exchange ((v,w),d)).2 := by
  have opposite (k : Pair) (z z' : Bool) (h : z ≠ z') :
      (exchange (k,z)).1.1 = (exchange (k,z')).1.2 := by
    obtain ⟨v,w⟩ := k
    cases z <;> cases z' <;> simp_all [exchange] <;> split_ifs <;> simp_all
  by_contra diff
  have e := opposite (exchange ((x,y),b)).1 _ _ diff
  rw [hk] at e
  conv_lhs at e => rw [← hk]
  exact hne (by simpa only [Prod.mk.eta,exchange_twice] using e)

abbrev Key (a h : ℕ) := Fin h × (Fin a → Pair)

/-- A padded directed class and copy address reindexed as a packet and
slot. All classes, including entirely padded classes, have addresses. -/
noncomputable def encode {a h : ℕ} (xy : Fin a → Pair) (copy : Fin (h*2^a)) :
    Key a h × Fin (2^a) :=
  let q := finProdFinEquiv.symm copy
  let z := fun i => exchange (xy i,bits a q.2 i)
  ((q.1,fun i => (z i).1),(bits a).symm fun i => (z i).2)

noncomputable def decode {a h : ℕ} (key : Key a h × Fin (2^a)) : (Fin a → Pair) × Fin (h*2^a) :=
  let z := fun i => exchange (key.1.2 i,bits a key.2 i)
  (fun i => (z i).1,finProdFinEquiv (key.1.1,(bits a).symm fun i => (z i).2))

theorem decode_encode {a h : ℕ} (xy : Fin a → Pair) (copy : Fin (h*2^a)) :
    decode (encode xy copy) = (xy,copy) := by
  simp [decode,encode,exchange_twice]
  exact finProdFinEquiv.apply_symm_apply copy

theorem encode_decode {a h : ℕ} (z : Key a h × Fin (2^a)) :
    encode (decode z).1 (decode z).2 = z := by
  obtain ⟨⟨j,xy⟩,b⟩ := z
  simp [decode,encode,exchange_twice]

theorem encode_orientation {a h : ℕ} (xy uv : Fin a → Pair) (c d : Fin (h*2^a)) (i : Fin a)
    (same : (encode xy c).1 = (encode uv d).1) (different : (xy i).1 ≠ (uv i).2) :
    (encode xy c).2.val/2^i.val%2 = (encode uv d).2.val/2^i.val%2 := by
  have hbits : bits a (encode xy c).2 i = bits a (encode uv d).2 i := by
    simp only [encode,Equiv.apply_symm_apply]
    exact orientation _ _ _ _ _ _ (congrArg (fun z : Key a h => z.2 i) same) different
  change (encode xy c).2.val.testBit i.val = (encode uv d).2.val.testBit i.val at hbits
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_decide] at hbits
  omega

theorem key_inventory (a h : ℕ) : Fintype.card (Key a h)*2^a =
    (h*2^a)*Fintype.card (Fin a → Fin 64)^2 := by
  simp [Key,Pair,Fintype.card_fun,← mul_pow,pow_two]
  ring

end ModeCount.PacketAddress
