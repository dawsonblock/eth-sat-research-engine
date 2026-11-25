import ModeCount.ConcreteBranch
import ModeCount.ParentFromChildren
import ModeCount.Schedule

namespace ModeCount.RawLayout
open Real Creation

/-- At the manuscript's depth-dependent parameters the retained count in a
sample obeys the branching estimate. The parent precision envelope and
size/depth invariants are inputs. The local precision inequality is derived. -/
theorem uniform_scheduled_retained_bound (C : ℕ) (hc : 1≤C) :
    ∃ cutoff, ∀ lam ≥ cutoff, ∀ {E P : Type*} [Fintype E] [Fintype P] [DecidableEq P]
    (rg cg : E → Fin 64) (pkt : E → P) (sl : E → ℕ), ∀ d s M A p w : ℕ, ∀ t : ℚ,
    let a := aSched lam d
    let u := uSched lam d
    let i := (padicValRat 2 t).toNat
    let pt := Creation.nodePrecision M a u p t
    (2^d)^6 ≤ C^2*lam → s≤M*lam → A≤C*s*(1+d*(40+8*lam)) →
    i<u → u≤a → u≤M → p≤A*2^(aPrev lam d) → 0<p → 0<w → 0<Fintype.card P →
    Fintype.card P*2^a ≤ 3*M →
    ((retained rg cg pkt sl i pt w).card:ℝ) ≤ exp (128*π*√34*M/√u) := by
  obtain ⟨limit,bound⟩ := scheduled_precision_bound C hc
  refine ⟨limit,?_⟩
  intro lam hl E P _ _ _ rg cg pkt sl d s M A p w t
  dsimp only
  intro hd hs hA hi hua huM hp hp0 hw hP hpack
  let u := uSched lam d
  let a := aSched lam d
  let i := (padicValRat 2 t).toNat
  let D := 2^(a-i)
  have hia : i≤a := hi.le.trans hua
  have scale : D*2^i=2^a := by
    rw [show D*2^i=2^(a-i+i) by rw [pow_add]]; congr 1; omega
  have heightBound : height M u*u≤4*M := by
    exact (Nat.div_mul_le_self (3*M+u-1) u).trans (by dsimp [u]; omega)
  have precision := bound lam hl d M s A p (height M u) i D hd hs hA hi scale heightBound hp
  have hp' : 0<Creation.nodePrecision M a u p t := by unfold Creation.nodePrecision; omega
  have hprec : Creation.nodePrecision M a u p t * u ≤ 34*M*D := by
    simpa only [Creation.nodePrecision,ModeCount.nodePrecision,Hermite.allowance,Nat.add_assoc,D,i] using precision
  apply retained_paper_bound pkt sl i _ w rg cg hw hp' hP (show 0<D by dsimp [D]; positivity)
    hpack scale (by exact_mod_cast Nat.zero_lt_of_lt hi) (by norm_num : (0:ℝ)≤34)
  exact_mod_cast hprec

theorem scheduled_retained_bound {E P : Type*} [Fintype E] [Fintype P] [DecidableEq P]
    (rg cg : E → Fin 64) (pkt : E → P) (sl : E → ℕ) (C : ℕ) (hc : 1≤C) :
    ∃ cutoff, ∀ lam ≥ cutoff, ∀ d s M A p w : ℕ, ∀ t : ℚ,
    let a := aSched lam d
    let u := uSched lam d
    let i := (padicValRat 2 t).toNat
    let pt := Creation.nodePrecision M a u p t
    (2^d)^6 ≤ C^2*lam → s≤M*lam → A≤C*s*(1+d*(40+8*lam)) →
    i<u → u≤a → u≤M → p≤A*2^(aPrev lam d) → 0<p → 0<w → 0<Fintype.card P →
    Fintype.card P*2^a ≤ 3*M →
    ((retained rg cg pkt sl i pt w).card:ℝ) ≤ exp (128*π*√34*M/√u) := by
  obtain ⟨cutoff,h⟩ := uniform_scheduled_retained_bound C hc
  exact ⟨cutoff,fun lam hl => h lam hl rg cg pkt sl⟩

end ModeCount.RawLayout
