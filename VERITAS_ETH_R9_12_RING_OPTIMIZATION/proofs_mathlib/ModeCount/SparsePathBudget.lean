import ModeCount.SparseHistory

namespace ModeCount.SparsePathBudget
open Finset SourceCNF SparseTraversal SparseInsertions SparseMarks SparseHistory SparseParameter
open scoped Classical
noncomputable section

/-- Each step charges a positive width below k. A right turn charges M^width
insertions of that width, including when k=2. -/
private theorem pivot {S : ClauseSet} {M k c : ℕ} {H : Clause} (red : Reduced S)
    (small : width k S) (hm : 2≤M) (step : pick S M=some (c,H)) (b : Bool) :
    ∃ i∈range (k-1), (if b then M^(i+1) else 1) ≤ added S (child S c H b) i := by
  have v := picked hm step
  obtain ⟨Q,hQ⟩ := card_pos.mp (show 0<(selected S c H).card by have := v.multiple; omega)
  obtain ⟨inS,ws,_⟩ := mem_filter.mp hQ
  have lim := small Q inS
  obtain ⟨a,r,count,sizes,_⟩ := split_changes red step hm
  cases b
  · refine ⟨H.card-1,mem_range.mpr (by have := v.proper; have := v.nonempty; omega),?_⟩
    have eq : H.card-1+1=H.card := by have := v.nonempty; omega
    simp [added,child,a,layer,eq]
    exact ⟨H,by simp⟩
  · let j := c-H.card
    have pos : 0<j := Nat.sub_pos_of_lt v.proper
    have less : j<k := by dsimp [j]; have := v.nonempty; omega
    have eq : j-1+1=j := by omega
    refine ⟨j-1,mem_range.mpr (by omega),?_⟩
    simp only [ite_true,added,child,r,eq]
    exact count.trans (card_le_card fun P hp => mem_filter.mpr ⟨mem_union_left _ hp,sizes _ hp⟩)

private def weighted (k : ℕ) (w T : ℕ → ℕ) := ∑ i∈range (k-1),w i*T i
private theorem add_weighted (k : ℕ) (w T U : ℕ → ℕ) :
    weighted k w (fun i => T i+U i)=weighted k w T+weighted k w U := by
  simp [weighted,mul_add,sum_add_distrib]

private theorem payments {M n k : ℕ} {root S old : ClauseSet} {ds T} (p : Path M root ds S old T)
    (hm : 2≤M) (red : Reduced root) (legal : bounded n root) (small : width k root) :
    ds.length≤weighted k (fun _ => 1) T ∧
    ds.count true * M^(k-1) ≤ weighted k (fun i => M^(k-2-i)) T := by
  induction p with
  | start => simp [weighted]
  | @take ds S old T c H prev step b ih =>
    obtain ⟨rs,_,ws,_,_⟩ := state prev hm red legal small
    let fees := added S (child S c H b)
    obtain ⟨i,hi,fee⟩ := pivot rs ws hm step b
    change (if b then M^(i+1) else 1)≤fees i at fee
    have take (w : ℕ → ℕ) : w i*fees i≤weighted k w fees :=
      single_le_sum (f:=fun l => w l*fees l) (fun _ _ => Nat.zero_le _) hi
    have len : 1≤weighted k (fun _ => 1) fees := by
      have h := take (fun _ => 1)
      simp only [one_mul] at h
      apply le_trans _ h
      cases b with
      | false => exact fee
      | true => exact (Nat.pow_pos (by omega : 0<M)).trans_le fee
    simp only [List.length_cons,add_weighted]
    refine ⟨Nat.add_le_add ih.1 len,?_⟩
    cases b with
    | false => simpa using ih.2.trans (Nat.le_add_right ..)
    | true =>
      have exp : k-2-i+(i+1)=k-1 := by have := mem_range.mp hi; omega
      have charge : M^(k-1)≤weighted k (fun l => M^(k-2-l)) fees := calc
        _ = M^(k-2-i)*M^(i+1) := by rw [←pow_add,exp]
        _ ≤ _ := (Nat.mul_le_mul_left _ fee).trans (take (fun l => M^(k-2-l)))
      simpa [Nat.add_mul] using Nat.add_le_add ih.2 charge

theorem path_limits {M n k : ℕ} {root S old : ClauseSet} {ds T} (p : Path M root ds S old T)
    (hm : 2≤M) (hk : 2≤k) (red : Reduced root) (legal : bounded n root) (small : width k root) :
    ds.length≤SparseParameter.cost k M*n ∧ ds.count true*M≤gamma k*n := by
  have ⟨len,right⟩ := payments p hm red legal small
  have ins := total_insertions p hm red legal small
  constructor
  · apply len.trans
    simp only [weighted,one_mul,SparseParameter.cost,mul_sum]
    rw [sum_mul]
    exact sum_le_sum fun i _ => ins i
  · have each (i) (hi : i∈range (k-1)) :
        M^(k-2-i)*T i ≤ (4*3^i*n)*M^(k-2) := calc
      _ ≤ M^(k-2-i)*(4*(3*M)^i*n) := Nat.mul_le_mul_left _ (ins i)
      _ = (4*3^i*n)*(M^(k-2-i)*M^i) := by rw [mul_pow]; ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by have := mem_range.mp hi; omega)]
    have upper := right.trans (sum_le_sum each)
    have exp : k-1=k-2+1 := by omega
    rw [show M^(k-1)=M^(k-2)*M by rw [exp,pow_succ],←sum_mul,←sum_mul,←mul_sum] at upper
    apply Nat.le_of_mul_le_mul_right (c:=M^(k-2)) _ (Nat.pow_pos (by omega))
    simpa [gamma,mul_assoc,mul_left_comm,mul_comm] using upper

end
end ModeCount.SparsePathBudget
