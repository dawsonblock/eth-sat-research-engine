import ModeCount.PrescribedSchedule

namespace ModeCount.Creation

/-- The global Python preflight uses H+1 for its packing checks and the
largest possible M at each depth for field capacity. This stronger test
also succeeds uniformly in the sufficiently-large regime. -/
theorem preflight_range (C : ℕ) :
    ∃ limit : ℕ, ∀ lam ≥ limit, ∀ s d : ℕ, 2^(lam-1) ≤ s → s ≤ 2^lam →
    let largest := C*s / 8^d
    let testSize := leafLimit s lam + 1
    let a := aSched lam d
    let u := uSched lam d
    leafLimit s lam < largest →
      (1≤u ∧ u≤a ∧ u≤testSize) ∧
      (2*(2^(12*a))^2*degreeLimit s≤testSize ∧ 2^a*2^(12*a)≤testSize ∧
       2*2^a≤degreeLimit s) ∧ largest*(2*2^a-1)+1 ≤ 2^(4*lam) := by
  obtain ⟨limit,pack⟩ := eventually_packing_schedule C
  obtain ⟨large,width⟩ := schedule_bound C
  refine ⟨max 1 (max limit large),?_⟩
  intro lam hl s d lo hi
  dsimp only
  intro active
  have hr : 0<lam.sqrt := Nat.sqrt_pos.mpr (by omega)
  let M := leafLimit s lam+1
  let upper := C*s/8^d
  have test : M≤upper := active
  have geom : upper*8^d≤C*s := Nat.div_mul_le_self _ _
  have upperBound : upper≤C*s := Nat.div_le_self _ _
  have threshold := (Nat.div_lt_iff_lt_mul hr).mp (show leafLimit s lam<M from Nat.lt_succ_self _)
  have hs : s ≤ M*lam.sqrt := by omega
  have hs' := hs.trans (Nat.mul_le_mul_right lam.sqrt test)
  have hd := depth_bound ((Nat.two_pow_pos _).trans_le lo) geom hs'
    (show lam.sqrt^2≤lam by simpa [pow_two] using Nat.sqrt_le lam)
  obtain ⟨first,second,third,_,fit⟩ := pack lam (by omega) d s M lo hi hs (test.trans upperBound)
  exact ⟨⟨(width lam (by omega) d hd).1, by unfold aSched; omega, fit⟩,
    ⟨first,second,third⟩,(pack lam (by omega) d s upper lo hi hs' upperBound).2.2.2.1⟩

end ModeCount.Creation
