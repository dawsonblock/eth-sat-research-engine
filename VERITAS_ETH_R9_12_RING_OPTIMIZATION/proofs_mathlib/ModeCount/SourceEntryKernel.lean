import ModeCount.SourceEntryKernelExpr
import ModeCount.DensePoint

namespace ModeCount.SourceEntry
open Finset
open scoped Classical
variable {A : Type*} [CommRing A]

/-- The shifted scale and signed quotient in _normalized_factor, expressed
in integers before either scalar is embedded into the extension ring. -/
def loopFactor (K : ℕ) (t s : ℤ) (z : A) : A :=
  if t-s=0 then z else
    let v := val2 (t-s)
    SourceEntryKernelExpr.factor (((t-s)/2^v : ℤ) : A) (((2^K : ℕ) >>> v : ℕ) : A) z

theorem loopFactor_eq (K : ℕ) (t s : ℤ) (z : A) (small : (t-s).natAbs < 2^K) :
    loopFactor K t s z = Normalized.factor K t s z := by
  by_cases hs : s=t
  · subst s; simp [loopFactor,Normalized.factor]
  · have nd : t-s ≠ 0 := by omega
    have hv := val2_lt nd small
    simp [loopFactor,Normalized.factor,nd,hs,SourceEntryKernelExpr.factor,oddPart,
      Nat.shiftRight_eq_div_pow,Nat.pow_div hv.le (by decide : 0<2)]

/-- Roots are visited in source order, excluding only the skipped slot.
The final scalar scale uses the three-argument Python pow at precision p. -/
def kernelLoop (roots : List ℤ) (K p : ℕ) (t d : ℤ) (z invOdd : A) : A :=
  let e := if t-d=0 then 0 else K-val2 (t-d)
  (((roots.filter fun s => s≠d).map (fun s => loopFactor K t s z)).prod) *
    (invOdd * (((2^e : ℕ) % (2^p) : ℕ) : A))

theorem kernelLoop_eq (roots : List ℤ) (hn : roots.Nodup) (K p : ℕ) (t d : ℤ) (z invOdd : A)
    (char : (2:A)^p=0) (small : ∀ s ∈ roots, (t-s).natAbs < 2^K) :
    kernelLoop roots K p t d z invOdd = Normalized.value roots.toFinset K t d z invOdd := by
  have mod_eq (v : ℕ) : ((v%(2^p) : ℕ) : A)=(v:A) := by
    have h := congrArg (fun n : ℕ => (n:A)) (Nat.mod_add_div v (2^p))
    simpa [Nat.cast_add,Nat.cast_mul,char] using h
  have roots_eq : (roots.filter (fun s => s≠d)).toFinset = roots.toFinset.erase d := by
    ext x; simp [and_comm]
  have productEq : (((roots.filter fun s => s≠d).map (fun s => loopFactor K t s z)).prod) =
      ∏ s ∈ roots.toFinset.erase d, Normalized.factor K t s z := by
    rw [← List.prod_toFinset _ (hn.filter _), roots_eq]
    apply prod_congr rfl
    intro s hs
    exact loopFactor_eq K t s z (small s (by simpa using (mem_erase.mp hs).2))
  rw [kernelLoop, productEq, mod_eq, Normalized.value]
  have eq : (t-d=0) ↔ d=t := by omega
  simp only [eq,Nat.cast_pow,Nat.cast_ofNat]
  ac_rfl

/-- The checked product at the exit of ring.inverse suffices to identify its
returned value with the abstract unit inverse in every successful execution. -/
theorem checked_inverse (unit out : A) (ok : unit*out=1) : out=Ring.inverse unit := by
  let u : Aˣ := ⟨unit,out,ok,by simpa [mul_comm] using ok⟩
  have hu : IsUnit unit := ⟨u,rfl⟩
  calc out = (Ring.inverse unit*unit)*out := by rw [Ring.inverse_mul_cancel unit hu,one_mul]
       _ = Ring.inverse unit := by rw [mul_assoc,ok,mul_one]

/-- A crossing coefficient returned by the two Cauchy loops, under the
explicit success check and the grid hypotheses used by recursion. -/
theorem kernel_mode (roots : List ℤ) (hn : roots.Nodup) (K i p : ℕ) (t d : ℤ)
    (b : ℕ) (z invOdd out : A) (char : (2:A)^p=0)
    (small : ∀ s ∈ roots, (t-s).natAbs < 2^K) (hd : d ∈ roots)
    (ok : loopFactor K t d z*out=1) :
    SourceEntryKernelExpr.mode (kernelLoop roots K p t d z invOdd)
      (SourceEntryKernelExpr.ratio ((2:A)^(i+1-val2 (t-d))) out) b =
    Normalized.value roots.toFinset K t d z invOdd *
      ((2:A)^(i+1-val2 (t-d))* Ring.inverse (Normalized.factor K t d z))^b := by
  rw [kernelLoop_eq roots hn K p t d z invOdd char small,checked_inverse _ _ ok,
    loopFactor_eq K t d z (small d hd)]
  rfl

end ModeCount.SourceEntry
