import ModeCount.HermiteFunctional
import ModeCount.NewtonArrays
import ModeCount.PythonRecoveryWord
import Mathlib.RingTheory.PowerSeries.WellKnown

/-- Reference formula for a single Taylor weight with its full Horner prefix. -/
def ModeCount.PythonRecoveryWord.weight (outer x : ℚ) (j : ℕ) (value : ℚ) : ℚ :=
  outer * x^j * value

namespace ModeCount.Hermite
open Finset Polynomial
open scoped Polynomial PowerSeries

/-- Successive entries appended to a single factor in recovery.functional. -/
def factorEntry (r : ℚ) (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => PythonRecoveryWord.factor (factorEntry r m k) r m ((k:ℚ)+1)

private theorem factor_succ (r : ℚ) (m k : ℕ) : factorEntry r m (k+1) =
    -factorEntry r m k * r * ((m:ℚ)+k)/(k+1) := by
  simp only [factorEntry,PythonRecoveryWord.factor]
  ring

private noncomputable def factorSeries (r : ℚ) (m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.rescale (-r) (PowerSeries.invOneSubPow ℚ m).val

theorem factorEntry_coeff (r : ℚ) (m k : ℕ) :
    factorEntry r m k = PowerSeries.coeff k (factorSeries r m) := by
  cases m with
  | zero =>
    induction k with
    | zero => simp [factorEntry,PythonRecoveryWord.factor,factorSeries,PowerSeries.invOneSubPow_zero]
    | succ k ih =>
      cases k with
      | zero => simp [factorEntry,PythonRecoveryWord.factor,factorSeries,PowerSeries.invOneSubPow_zero]
      | succ k =>
        rw [factor_succ, ih]
        simp [factorSeries,PowerSeries.invOneSubPow_zero,PowerSeries.coeff_one]
  | succ m =>
    simp only [factorSeries,PowerSeries.coeff_rescale,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk]
    induction k with
    | zero => simp [factorEntry]
    | succ k ih =>
      have hn := Nat.choose_mul_succ_eq (m+k) m
      rw [show m+k+1-m=k+1 by omega] at hn
      have eq : (((m+k).choose m : ℕ):ℚ)*((m:ℚ)+k+1)=
          (((m+k+1).choose m : ℕ):ℚ)*((k:ℚ)+1) := by exact_mod_cast hn
      rw [factor_succ,ih,pow_succ]
      push_cast
      apply (div_eq_iff (by positivity)).mpr
      rw [show m+(k+1)=m+k+1 by omega]
      linear_combination (norm := ring) (-r)^k*(-r)*eq

private theorem factorSeries_inverse (r : ℚ) (m : ℕ) :
    factorSeries r m * (1+PowerSeries.C r * PowerSeries.X)^m = 1 := by
  have eq := (PowerSeries.invOneSubPow ℚ m).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at eq
  have h := congrArg (PowerSeries.rescale (-r)) eq
  simpa [factorSeries,PowerSeries.rescale_X] using h

/-- Coefficients below the requested precision in the truncated convolution.
For output k, the visited pairs are exactly (i,k-i) for 0 ≤ i ≤ k. -/
def factorStep (n : ℕ) (state : ℕ → ℚ) (rm : ℚ × ℕ) (k : ℕ) : ℚ :=
  if k<n then ∑ i ∈ range (k+1), state i * factorEntry rm.1 rm.2 (k-i) else 0

private theorem fold_factors (n : ℕ) (factors : List (ℚ × ℕ)) (state : ℕ → ℚ)
    (s : ℚ⟦X⟧) (hs : ∀ j<n, state j = PowerSeries.coeff j s) (j : ℕ) (hj : j<n) :
    factors.foldl (factorStep n) state j = PowerSeries.coeff j
      (s * (factors.map (fun rm => factorSeries rm.1 rm.2)).prod) := by
  induction factors generalizing state s with
  | nil => simpa using hs j hj
  | cons f fs ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,← mul_assoc]
    apply ih
    intro k hk
    rw [factorStep,if_pos hk,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l => PowerSeries.coeff i s * PowerSeries.coeff l (factorSeries f.1 f.2))]
    apply sum_congr rfl
    intro i hi
    rw [hs i (by have := mem_range.mp hi; omega),factorEntry_coeff]

private noncomputable def factorsAt (S : Finset ℚ) (q : ℚ → ℕ) (t α : ℚ) :=
  (S.erase t).toList.map (fun v => (α/(t-v),q v))

private theorem shifted_outer (S : Finset ℚ) (q : ℚ → ℕ) (t α : ℚ) :
    (outer S q t).comp (C α*X+C t) =
      ∏ v ∈ S.erase t, (1 + C (α/(t-v))*X)^(q v) := by
  classical
  simp only [outer, modulus, eval_prod, eval_pow, eval_sub, eval_X,eval_C,
    mul_comp,C_comp,Polynomial.prod_comp,pow_comp,sub_comp,X_comp]
  rw [← Finset.prod_inv_distrib, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro v hv
  have hn := sub_ne_zero.mpr (ne_of_mem_erase hv).symm
  rw [← inv_pow, map_pow, ← mul_pow]
  congr 1
  have one : C ((t-v)⁻¹) * (C t-C v) = (1:ℚ[X]) := by
    rw [←map_sub,←map_mul,inv_mul_cancel₀ hn,map_one]
  rw [div_eq_mul_inv, map_mul]
  linear_combination (norm := ring) one

private theorem outer_zero (S : Finset ℚ) (q : ℚ → ℕ) (t : ℚ) :
    (outer S q t).eval 0 = ∏ v ∈ S.erase t, (-v/(t-v))^(q v) := by
  classical
  simp only [outer,modulus,eval_mul,eval_C,eval_prod,eval_pow,eval_sub,eval_X,zero_sub]
  rw [← Finset.prod_inv_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro v hv
  rw [←inv_pow,←mul_pow,div_eq_mul_inv,mul_comm]

private theorem series_prefix (P : ℚ[X]) (s : ℚ⟦X⟧) (n : ℕ) (hp : P.eval 0 = 1)
    (hinv : s*P.toPowerSeries=1) {k : ℕ} (hk : k<n) :
    PowerSeries.coeff k s = (inverseJet P n).coeff k := by
  have root : X ∣ 1-P := X_dvd_iff.mpr (by simpa [coeff_zero_eq_eval_zero] using sub_eq_zero.mpr hp.symm)
  have hg := geom_sum_mul_neg (1-P) n
  have hd : X^n ∣ P*inverseJet P n-1 := by
    rw [show P*inverseJet P n-1 = -((1-P)^n) by unfold inverseJet; linear_combination hg]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd root n)
  obtain ⟨g,eq⟩ := hd
  have coe := congrArg Polynomial.toPowerSeries eq
  simp only [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one,Polynomial.coe_pow,
    Polynomial.coe_X] at coe
  have dv : PowerSeries.X^n ∣ (inverseJet P n).toPowerSeries - s := by
    refine ⟨s*g.toPowerSeries,?_⟩
    calc _ = s*(P.toPowerSeries*(inverseJet P n).toPowerSeries-1) := by rw [mul_sub,←mul_assoc,hinv,one_mul,mul_one]
         _ = _ := by rw [coe]; ring
  have zero := PowerSeries.X_pow_dvd_iff.mp dv k hk
  exact (sub_eq_zero.mp (by simpa only [map_sub,Polynomial.coeff_coe] using zero)).symm

private def sourceHorner (x : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0,_ => 0
  | n+1,v => PythonRecoveryWord.horner (sourceHorner x n (fun j => v (j+1))) x (v 0)

private theorem sourceHorner_eq (x : ℚ) (n : ℕ) (v : ℕ → ℚ) :
    sourceHorner x n v = NewtonArrays.horner x n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [sourceHorner,PythonRecoveryWord.horner,NewtonArrays.horner,ih]

private theorem horner_last (x : ℚ) (n : ℕ) (v : ℕ → ℚ) :
    NewtonArrays.horner x (n+1) v = NewtonArrays.horner x n v + v n*x^n := by
  simp only [NewtonArrays.horner_eq, NewtonArrays.poly, NativeProduct.value,
    eval_finsetSum, eval_add, eval_mul, eval_C, eval_pow, eval_X, sum_range_succ]

/-- State after j transitions of the weight loop. The fixed tail scale is
computed only once by the executable. -/
def rollingWeight (outer x : ℚ) (q : ℕ) (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => PythonRecoveryWord.initialWeight outer (sourceHorner x q v)
  | j+1 => PythonRecoveryWord.advanceWeight (rollingWeight outer x q v j) x
      (PythonRecoveryWord.tailScale outer x q) (v (q-(j+1)))

theorem rollingWeight_eq (outer x : ℚ) (q : ℕ) (v : ℕ → ℚ) (j : ℕ) (hj : j<q) :
    rollingWeight outer x q v j =
      PythonRecoveryWord.weight outer x j (NewtonArrays.horner x (q-j) v) := by
  induction j with
  | zero => simp [rollingWeight, PythonRecoveryWord.initialWeight, PythonRecoveryWord.weight,
      sourceHorner_eq]
  | succ j ih =>
    let n := q-(j+1)
    have prev : q-j=n+1 := by dsimp [n]; omega
    have powers : x^q=x^(j+1)*x^n := by rw [←pow_add]; congr 1; dsimp [n]; omega
    rw [rollingWeight, ih (by omega), prev, horner_last]
    change (outer*x^j*(NewtonArrays.horner x n v + v n*x^n))*x -
      outer*x^q*v n = outer*x^(j+1)*NewtonArrays.horner x n v
    rw [powers,pow_succ]; ring

/-- Weights obtained from the local factor recurrences, convolution and reverse
Horner loop, on an arbitrary finite rational grid at every retained order. -/
noncomputable def loopWeight (S : Finset ℚ) (q : ℚ → ℕ) (t α : ℚ) (j : ℕ) : ℚ :=
  let inv := (factorsAt S q t α).foldl (factorStep (q t)) (fun k => if k=0 then 1 else 0)
  rollingWeight (∏ v ∈ S.erase t, (-v/(t-v))^(q v)) (-t/α) (q t) inv j

theorem loopWeight_eq (S : Finset ℚ) (q : ℚ → ℕ) (t α : ℚ) (j : ℕ) (hj : j<q t) :
    loopWeight S q t α j = weight ((outer S q t).eval 0) (-t/α)
      (inverseJet ((outer S q t).comp (C α*X+C t)) (q t)).coeff (q t-1) j := by
  classical
  let P := (outer S q t).comp (C α*X+C t)
  let fs := factorsAt S q t α
  let s := (fs.map (fun rm => factorSeries rm.1 rm.2)).prod
  have hinv : s*P.toPowerSeries=1 := by
    change s * Polynomial.coeToPowerSeries.ringHom P = 1
    simp only [s,fs,factorsAt,P,shifted_outer,List.map_map,Function.comp_def,Finset.prod_map_toList,
      map_prod,map_pow,map_add,map_one,map_mul,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C,Polynomial.coe_X,← prod_mul_distrib]
    simp [factorSeries_inverse]
  have jetEq (k : ℕ) (hk : k<q t) :
      fs.foldl (factorStep (q t)) (fun n => if n=0 then 1 else 0) k =
      (inverseJet P (q t)).coeff k := by
    have h := fold_factors (q t) fs (fun n => if n=0 then 1 else 0) 1 (fun i _ => by simp [PowerSeries.coeff_one]) k hk
    rw [one_mul] at h
    exact h.trans (series_prefix P s _ (by simp [P,outer_self]) hinv hk)
  let x := -t/α
  rw [loopWeight,rollingWeight_eq _ _ _ _ _ hj,PythonRecoveryWord.weight,← outer_zero,NewtonArrays.horner_eq]
  simp only [NewtonArrays.poly,NativeProduct.value,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,weight]
  rw [show q t-1+1=q t by omega, mul_assoc, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [jetEq r (by have := mem_range.mp hr; omega),pow_add]
  ring

end ModeCount.Hermite
