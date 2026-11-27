import ModeCount.SourceCostTree

/-! Local costs are indexed by actual occurrences in a recursive call tree.
Each request is paid for at its parent, even if two requests have identical inputs. -/
namespace ModeCount.CallTree

mutual
def billed (localCost : List CallTree → ℕ) : CallTree → ℕ
  | node cs => localCost cs + billedList localCost cs
def billedList (localCost : List CallTree → ℕ) : List CallTree → ℕ
  | [] => 0
  | t :: ts => billed localCost t + billedList localCost ts
end

def leafIndicator (cs : List CallTree) : ℕ := if cs.isEmpty then 1 else 0

def allowance (P E : ℕ) (cs : List CallTree) : ℕ :=
  P * (1 + cs.length + E * leafIndicator cs)

mutual
theorem allowance_exact (P E : ℕ) : ∀ t : CallTree,
    billed (allowance P E) t + P = P * (2 * t.size + E * billed leafIndicator t)
  | node cs => by
    have ih := forest_allowance_exact P E cs
    simp only [billed, allowance, size, Nat.mul_add, Nat.mul_one] at *
    omega
theorem forest_allowance_exact (P E : ℕ) : ∀ cs : List CallTree,
    billedList (allowance P E) cs + P * cs.length =
      P * (2 * sizeList cs + E * billedList leafIndicator cs)
  | [] => by simp [billedList,sizeList]
  | t :: ts => by
    have ht := allowance_exact P E t
    have hs := forest_allowance_exact P E ts
    simp only [billedList, sizeList, List.length_cons, Nat.mul_add, Nat.mul_one] at *
    omega
end

/-- Different occurrences of the same subtree may record different costs. -/
inductive Accounted (P E : ℕ) : CallTree → ℕ → Prop where
  | node (requests : List (CallTree × ℕ)) (localWork : ℕ)
      (bound : localWork ≤ allowance P E (requests.map Prod.fst))
      (sub : ∀ pair ∈ requests, Accounted P E pair.1 pair.2) :
      Accounted P E (.node (requests.map Prod.fst)) (localWork+(requests.map Prod.snd).sum)

private theorem childSum (f : List CallTree → ℕ) (xs : List (CallTree × ℕ))
    (h : ∀ v ∈ xs, v.2 ≤ billed f v.1) :
    (xs.map Prod.snd).sum ≤ billedList f (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [billedList]
  | cons x xs ih => exact Nat.add_le_add (h x List.mem_cons_self)
                      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- One child charge per nonroot occurrence and one surcharge per leaf. -/
theorem total_from_local {P E cost : ℕ} {t : CallTree} (run : Accounted P E t cost) :
    cost + P ≤ P * (2 * t.size + E * billed leafIndicator t) := by
  rw [← allowance_exact]
  apply Nat.add_le_add_right
  induction run with
  | node requests localWork bound sub ih => exact Nat.add_le_add bound (childSum _ requests ih)

mutual
theorem leaves_le_size : ∀ t, billed leafIndicator t ≤ size t
  | node cs => by
    have h : leafIndicator cs ≤ 1 := by simp only [leafIndicator]; split <;> decide
    exact Nat.add_le_add h (forest_leaves_le_size cs)
theorem forest_leaves_le_size : ∀ cs, billedList leafIndicator cs ≤ sizeList cs
  | [] => by simp [billedList,sizeList]
  | t :: ts => Nat.add_le_add (leaves_le_size t) (forest_leaves_le_size ts)
end
end ModeCount.CallTree

namespace ModeCount.SourceCost
open CallTree Creation Real

/-- Combine the address-derived call bound, a local bill at each occurrence,
and a leaf entry bound. P covers ordinary bit work per request or assignment. -/
theorem scheduled_charge_bound (C : ℕ) (hc : 1≤C) :
    ∃ cut, ∀ lam ≥ cut, ∀ {F ell s} {T : Input F ell} {tree : CallTree},
    2^(lam-1) ≤ s → s ≤ 2^lam → T.depth = 0 → Reachable C s lam T →
    Execution s lam T tree → ∀ (P E cost : ℕ) (K : ℝ), 0 ≤ K →
    (E : ℝ) ≤ exp (K*s/√(lam:ℝ)) →
    Accounted P (2^(s/lam.sqrt+1)*E) tree cost →
    (cost : ℝ) ≤ 3*P*exp ((2^11*(2*π*√34)*C+1+3+K)*s/√(lam:ℝ)) := by
  obtain ⟨cut,callBound⟩ := execution_calls C hc
  refine ⟨max cut 4,?_⟩
  intro lam hl F ell s T tree lo hi root access run P E cost K hK entry bill
  have hl4 : 4≤lam := le_of_max_le_right hl
  have lams : lam ≤ s := by have := Nat.lt_two_pow_self (n:=lam-1); omega
  have leaves := direct_leaf_le (s:=s) hl4 (by omega) ((Nat.sqrt_le_self lam).trans lams)
  let unit := (s:ℝ)/√(lam:ℝ)
  let A : ℝ := 2^11*(2*π*√34)*C+1
  have treeBound : (tree.size:ℝ) ≤ exp (A*unit) := by
    simpa [A,unit,mul_div_assoc] using callBound lam (le_of_max_le_left hl) lo hi root access run
  have evalBound : ((2^(s/lam.sqrt+1)*E : ℕ):ℝ) ≤ exp ((3+K)*unit) := by
    rw [add_mul,exp_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul (by simpa [unit,mul_div_assoc] using leaves)
      (by simpa [unit,mul_div_assoc] using entry) (by positivity) (by positivity)
  have nonneg : 0≤unit := by dsimp [unit]; positivity
  have one : 1≤exp ((3+K)*unit) := one_le_exp (by positivity)
  have natBill := total_from_local bill
  have natCost : cost ≤ P*(2*tree.size + (2^(s/lam.sqrt+1)*E)*tree.size) := by
    exact (Nat.le_add_right cost P).trans (natBill.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (leaves_le_size tree)) _)))
  calc (cost:ℝ) ≤ P*(2*(tree.size:ℝ) + ((2^(s/lam.sqrt+1)*E : ℕ):ℝ)*tree.size) := by exact_mod_cast natCost
       _ ≤ P*(2*tree.size*exp ((3+K)*unit) + exp ((3+K)*unit)*tree.size) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P)
            apply add_le_add
            · simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0≤2*(tree.size:ℝ) by positivity)
            · exact mul_le_mul_of_nonneg_right evalBound (Nat.cast_nonneg _)
       _ = 3*P*((tree.size:ℝ)*exp ((3+K)*unit)) := by ring
       _ ≤ 3*P*(exp (A*unit)*exp ((3+K)*unit)) := by gcongr
       _ = _ := by rw [←exp_add]; congr 2; dsimp [A,unit]; ring

end ModeCount.SourceCost
