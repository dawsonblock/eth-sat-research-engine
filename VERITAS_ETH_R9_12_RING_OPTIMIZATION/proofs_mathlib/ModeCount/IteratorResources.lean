import ModeCount.PaddedChannels
import ModeCount.ScheduledBranch

namespace ModeCount.PythonOdometer
open Real Creation

/-- Every exponent stored at a suspension is below p. This uses positivity
of every weight, including on channels with an empty source. -/
private theorem each_digit {ws bs : List ℕ} (hpos : ∀ w∈ws,0<w)
    (hlen : ws.length=bs.length) {x : ℕ} (hx : x∈bs) : x≤wsum ws bs := by
  induction ws generalizing bs with
  | nil => cases bs <;> simp_all
  | cons w ws ih =>
    cases bs with
    | nil => simp at hx
    | cons b bs =>
      change x≤w*b+wsum ws bs
      rcases List.mem_cons.1 hx with he|he
      · have hw := hpos w (by simp)
        have hb : b≤w*b := Nat.le_mul_of_pos_left _ hw
        omega
      · have h := ih (fun v hv => hpos v (by simp [hv])) (by simpa using hlen) he
        omega

theorem vector_payload {ws : List ℕ} {p : ℕ} (pos : ∀ w∈ws,0<w)
    (b : {b // b∈enum ws p}) :
    b.val.length=ws.length ∧ (∀ x∈b.val,x<p) ∧
    ((b.val.map Nat.size).sum)*2 ≤ 2*ws.length*p.size := by
  obtain ⟨len,fit⟩ := (mem_enum pos).1 b.property
  have digit (x) (hx : x∈b.val) : x<p := (each_digit pos len.symm hx).trans_lt fit
  have sum_le (xs : List ℕ) (small : ∀ x∈xs,x<p) :
      (xs.map Nat.size).sum ≤ xs.length*p.size := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := Nat.size_le_size (small x (by simp)).le
      have t := ih (fun n hn => small n (by simp [hn]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact ⟨len,digit,by rw [← len]; nlinarith [sum_le b.val digit]⟩

/-- The local precision hypothesis of the partition estimate is derived from
the prescribed schedule. q is the number of packets; active may be zero. -/
theorem scheduled_vectors (C : ℕ) (hc : 1≤C) :
    ∃ cutoff, ∀ lam ≥ cutoff, ∀ d s M A p w q active : ℕ, ∀ t : ℚ,
    let a := aSched lam d
    let u := uSched lam d
    let i := (padicValRat 2 t).toNat
    let pt := Creation.nodePrecision M a u p t
    (2^d)^6 ≤ C^2*lam → s≤M*lam → A≤C*s*(1+d*(40+8*lam)) →
    i<u → u≤a → u≤M → p≤A*2^(aPrev lam d) → 0<p → 0<w →
    active≤q → q*2^a ≤ 3*M →
    ((enum (weights (active*2^(i+1)) w pt) pt).length:ℝ) ≤ exp (2*π*√34*M/√u) := by
  obtain ⟨cut,bound⟩ := scheduled_precision_bound C hc
  refine ⟨cut,?_⟩
  intro lam hl d s M A p w q active t
  dsimp only
  intro hd hs hA hi hua huM hp hp0 hw hactive hpack
  let u := uSched lam d
  let a := aSched lam d
  let i := (padicValRat 2 t).toNat
  let D := 2^(a-i)
  have hia : i≤a := hi.le.trans hua
  have scale : D*2^i=2^a := by
    rw [show D*2^i=2^(a-i+i) by rw [pow_add]]; congr 1; omega
  have heightBound : height M u*u≤4*M :=
    (Nat.div_mul_le_self (3*M+u-1) u).trans (by dsimp [u]; omega)
  have prec := bound lam hl d M s A p (height M u) i D hd hs hA hi scale heightBound hp
  have hp' : 0<Creation.nodePrecision M a u p t := by unfold Creation.nodePrecision; omega
  have hprec : Creation.nodePrecision M a u p t * u ≤ 34*M*D := by
    simpa only [Creation.nodePrecision,ModeCount.nodePrecision,Hermite.allowance,Nat.add_assoc,D,i] using prec
  change q*2^a ≤ 3*M at hpack
  have mult : active*2^(i+1)*D ≤ 6*M := by
    calc active*2^(i+1)*D = 2*(active*2^a) := by rw [←scale,pow_succ]; ring
         _ ≤ 2*(q*2^a) := by gcongr
         _ ≤ 6*M := by omega
  exact padded_tuple_count hw hp' mult (show 0<D by dsimp [D]; positivity)
    (by exact_mod_cast Nat.zero_lt_of_lt hi) (by norm_num) (by exact_mod_cast hprec)

end ModeCount.PythonOdometer
