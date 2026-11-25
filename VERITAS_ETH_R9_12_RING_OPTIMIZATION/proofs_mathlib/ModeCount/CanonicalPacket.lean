import ModeCount.PythonPacketSlot

namespace ModeCount.CanonicalPacket
open PythonPacketSlot
def sorted (v : Pair) : Pair := (min v.1 v.2, max v.1 v.2)
def pattern (xs : List Pair) := xs.map sorted
def equalCount (xs : List Pair) := xs.countP (fun v => v.1=v.2)
def copies (xs : List Pair) := 2^(equalCount xs)

def interleave : List Pair → ℕ → ℕ
  | [],_ => 0
  | v::xs,c =>
    if v.1=v.2 then c%2 + 2*interleave xs (c/2)
    else (decide (v.2<v.1)).toNat + 2*interleave xs c

/-- Read an orientation at every coordinate, retaining only bits at equal
symbols to reconstruct the packed copy number. -/
def unpack : List Pair → ℕ → List Pair × ℕ
  | [],_ => ([],0)
  | v::vs,s =>
    let tail := unpack vs (s/2)
    let b := s%2
    ((if b=0 then v else v.swap)::tail.1,
     if v.1=v.2 then b+2*tail.2 else tail.2)

private theorem insert_bit (s i : ℕ) (b : Bool) (hs : s<2^i) :
    s ||| (b.toNat <<< i) = s+2^i*b.toNat := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm b.toNat,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt hs,Nat.add_comm]

/-- The low-bit transducer is the actual forward slot-writing loop at any
prefix. Rank counts only earlier equal coordinates. -/
theorem source_loop (xs : List Pair) (copy rank i s : ℕ) (hs : s<2^i) :
    PythonPacketSlot.encode xs copy rank i s = s + 2^i*interleave xs (copy/2^rank) := by
  induction xs generalizing rank i s with
  | nil => simp [PythonPacketSlot.encode,interleave]
  | cons v xs ih =>
    let b := if v.1=v.2 then copy.testBit rank else decide (v.2<v.1)
    let n := s ||| (b.toNat <<< i)
    change PythonPacketSlot.encode xs copy (if v.1=v.2 then rank+1 else rank) (i+1) n = _
    have hn : n=s+2^i*b.toNat := insert_bit s i b hs
    have bound : n<2^(i+1) := by rw [hn,pow_succ]; cases b <;> simp <;> omega
    rw [ih _ _ _ bound,hn,pow_succ]
    by_cases same : v.1=v.2
    · simp only [same,if_true,interleave,b,Nat.toNat_testBit,pow_succ,Nat.div_div_eq_div_mul]
      ring
    · simp only [same,if_false,interleave,b]; ring

private theorem digit (b tail : ℕ) (hb : b<2) :
    (b+2*tail)%2=b ∧ (b+2*tail)/2=tail := by omega

/-- Decoding the slot restores the directed word and all low copy bits. -/
theorem unpack_interleave (xs : List Pair) (c : ℕ) :
    unpack (pattern xs) (interleave xs c) = (xs,c%copies xs) := by
  induction xs generalizing c with
  | nil => simp [pattern,interleave,unpack,copies,equalCount,Nat.mod_one]
  | cons v xs ih =>
    have d0 := digit (c%2) (interleave xs (c/2)) (by omega)
    have d1 := digit (decide (v.2<v.1)).toNat (interleave xs c) (by cases decide (v.2<v.1) <;> decide)
    change unpack (sorted v :: pattern xs) _ = _
    rcases lt_trichotomy v.1 v.2 with h|h|h
    · simp [interleave,unpack,sorted,h,h.ne,h.ne',not_lt_of_ge h.le,min_eq_left h.le,max_eq_right h.le,
          copies,equalCount,List.countP_cons,ih,d1] at *
    · obtain ⟨x,y⟩ := v
      change x=y at h
      subst y
      have low : c%2+2*(c/2%copies xs) = c%(2*copies xs) := by
        rw [Nat.mod_mul]
      simp [interleave,unpack,sorted,copies,equalCount,List.countP_cons,ih,d0,pow_succ,Nat.mul_comm] at *
      exact low
    · have restore := ih c
      simp [interleave,unpack,sorted,h,h.ne',h.ne,not_lt_of_ge h.le,min_eq_right h.le,max_eq_left h.le,
          copies,equalCount,List.countP_cons,ih,d1] at d1 ⊢ <;> simp_all [copies,equalCount]


theorem copies_pattern (xs : List Pair) : copies (pattern xs)=copies xs := by
  unfold copies equalCount pattern
  congr 1
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    have eq : (sorted v).1=(sorted v).2 ↔ v.1=v.2 := by unfold sorted; simp
    simp_all [List.countP_cons]

def encodeAddress (xs : List Pair) (offset : ℕ) : List Pair × ℕ × ℕ :=
  let c := copies xs
  (pattern xs,offset/c,PythonPacketSlot.encode xs (offset%c) 0 0 0)

def decodeAddress (key : List Pair × ℕ × ℕ) : List Pair × ℕ :=
  let data := unpack key.1 key.2.2
  (data.1,key.2.1*copies key.1+data.2)

theorem left_inverse (xs : List Pair) (offset : ℕ) :
    decodeAddress (encodeAddress xs offset)=(xs,offset) := by
  simp [decodeAddress,encodeAddress,source_loop _ _ _ _ _ (by decide : 0<2^0),
    unpack_interleave,copies_pattern,Nat.div_add_mod,Nat.mul_comm]

theorem occurrence_injective {xs ys : List Pair} {x y : ℕ}
    (h : encodeAddress xs x=encodeAddress ys y) : xs=ys ∧ x=y := by
  have := congrArg decodeAddress h
  simpa [left_inverse] using this

theorem unpack_full (ps : List Pair) (s : ℕ) (valid : ∀ v∈ps,v.1≤v.2)
    (bound : s<2^ps.length) :
    pattern (unpack ps s).1=ps ∧ (unpack ps s).2<copies ps ∧
      interleave (unpack ps s).1 (unpack ps s).2=s := by
  induction ps generalizing s with
  | nil => simp [unpack,pattern,copies,equalCount,interleave] at *; omega
  | cons v ps ih =>
    have ordered := valid v (by simp)
    have small : s/2<2^ps.length := by simp [pow_succ] at bound; omega
    obtain ⟨pat,lim,rec⟩ := ih (s/2) (fun v hv => valid v (by simp [hv])) small
    have bit : s%2=0 ∨ s%2=1 := by omega
    rcases v with ⟨x,y⟩
    change x≤y at ordered
    rcases eq_or_lt_of_le ordered with h|h
    · subst y
      rcases bit with bit|bit <;>
        simp [unpack,bit,pattern,sorted,interleave,copies,equalCount,List.countP_cons,pow_succ] at pat lim rec ⊢ <;>
        simp_all [Nat.add_mul_div_left] <;> omega
    · rcases bit with bit|bit <;>
        simp [unpack,bit,pattern,sorted,interleave,copies,equalCount,List.countP_cons,h,h.ne,h.ne',
          not_lt_of_ge h.le,min_eq_left h.le,min_eq_right h.le,max_eq_left h.le,max_eq_right h.le] at pat lim rec ⊢ <;>
        simp_all <;> omega

theorem right_inverse (ps : List Pair) (packet slot : ℕ) (valid : ∀ v∈ps,v.1≤v.2)
    (bound : slot<2^ps.length) :
    let data := decodeAddress (ps,packet,slot)
    encodeAddress data.1 data.2=(ps,packet,slot) := by
  obtain ⟨pat,lim,rec⟩ := unpack_full ps slot valid bound
  have cp : copies (unpack ps slot).1=copies ps := by rw [← copies_pattern,pat]
  have pos : 0<copies ps := by unfold copies; positivity
  simp [decodeAddress,encodeAddress,source_loop _ _ _ _ _ (by decide : 0<2^0),
    pat,cp,Nat.mul_add_div pos,Nat.div_eq_of_lt lim,Nat.mod_eq_of_lt lim,rec]
  rw [Nat.mul_comm packet,Nat.mul_add_div pos,Nat.div_eq_of_lt lim,Nat.add_zero]

end ModeCount.CanonicalPacket
