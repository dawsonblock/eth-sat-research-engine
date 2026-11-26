import ModeCount.TannerLocal

namespace ModeCount.TannerSearch
open Finset TannerChecks TannerWalsh
open scoped Classical
noncomputable section
variable {m c d l : ℕ}

private theorem rectangle (a b : ℕ) (f : Fin a → Fin b → Bool) :
    ∃ t<2^(a*b), ∀ i j,t.testBit (i.val*b+j.val)=f i j := by
  let g (n : Fin (a*b)) := f (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
  let word := (PacketAddress.bits (a*b)).symm g
  refine ⟨word.val,word.isLt,fun i j => ?_⟩
  have eq := congrFun ((PacketAddress.bits (a*b)).apply_symm_apply g) (finProdFinEquiv (i,j))
  change word.val.testBit (j.val+b*i.val)=_ at eq
  have rhs : g (finProdFinEquiv (i,j))=f i j := by unfold g; rw [Equiv.symm_apply_apply]
  simpa only [Nat.mul_comm i.val b,Nat.add_comm (b*i.val) j.val] using eq.trans rhs

private theorem local_found {L : ℕ} (existsRows : ∃ rows : Fin c → Ports d,validLocal d L rows) :
    ∃ rows, findLocal c d L=some rows := by
  obtain ⟨R,ok⟩ := existsRows
  obtain ⟨b,small,code⟩ := rectangle c d (fun i j => decide (j∈R i))
  have same : localRows b c d = R := by
    funext i; ext j; simp [localRows,code]
  simp [findLocal]
  have h : ∃ a,validLocal d L (localRows a c d) := ⟨b,same ▸ ok⟩
  exact ⟨Nat.find h,Nat.find_spec h,(Nat.find_min' h (same ▸ ok)).trans_lt small,fun _ => Nat.find_min h⟩

private theorem shifts_found {L : ℕ} (existsShifts : ∃ s : Fin d → Word l,Biased s L) :
    ∃ s,findShifts l d L=some s := by
  obtain ⟨s,ok⟩ := existsShifts
  obtain ⟨b,small,code⟩ := rectangle d l s
  have same : shifts b l d=s := funext fun i => funext fun j => code i j
  simp [findShifts]
  have h : ∃ a,Biased (shifts a l d) L := ⟨b,same ▸ ok⟩
  exact ⟨Nat.find h,Nat.find_spec h,(Nat.find_min' h (same ▸ ok)).trans_lt small,fun _ => Nat.find_min h⟩

def degree (m B : ℕ) := min m (320000*B^2*m.size^3)
def checks (d B : ℕ) := (d-1)/(8*B)+1

private theorem degree_pos {m B : ℕ} (hm : 0 < m) (hb : 0<B) : 0<degree m B := by
  have := Nat.size_pos.mpr hm
  unfold degree; positivity

private theorem enough {m B : ℕ} (hm : 0 < m) (hb : 0<B) : ∃ l, m≤2^l*degree m B :=
  ⟨m.size,(Nat.lt_size_self m).le.trans (Nat.le_mul_of_pos_right _ (degree_pos hm hb))⟩

def width (m B : ℕ) (hm : 0 < m) (hb : 0<B) := Nat.find (enough hm hb)

theorem room {m B : ℕ} (hm : 0 < m) (hb : 0<B) : m≤2^(width m B hm hb)*degree m B :=
  Nat.find_spec (enough hm hb)

private theorem bias_exists {m B : ℕ} (hm : 0 < m) (hb : 0<B) :
    ∃ s : Fin (degree m B) → Word (width m B hm hb),Biased s (100*B*m.size) := by
  let e := width m B hm hb
  have sz := Nat.size_pos.mpr hm
  by_cases h : e=0
  · refine ⟨fun _ => zero _,fun b nz => ?_⟩
    apply False.elim (nz _)
    funext i
    have := i.isLt; change i.val<e at this; omega
  · have small : e ≤ m.size := Nat.find_min' (enough hm hb)
      ((Nat.lt_size_self m).le.trans (Nat.le_mul_of_pos_right _ (degree_pos hm hb)))
    have no : ¬ m≤2^0*degree m B := Nat.find_min (enough hm hb) (Nat.pos_of_ne_zero h)
    have eq : degree m B=320000*B^2*m.size^3 := by
      unfold degree at *
      simp only [pow_zero,one_mul] at no
      omega
    rw [eq]
    exact TannerBias.paper_shifts e B m.size hb sz (by omega)

def localSearch (c d L : ℕ) :=
  if (d-1)/L=0 then some (fun _ : Fin c => (∅ : Ports d)) else findLocal c d L

def shiftSearch (l d L : ℕ) :=
  if l=0 then some (fun _ : Fin d => zero l) else findShifts l d L

theorem local_result {m B : ℕ} (hm : 0 < m) (hb : 0<B) :
    let d := degree m B
    let L := 100*B*m.size
    ∃ rows,localSearch (checks d B) d L=some rows ∧ validLocal d L rows := by
  dsimp only
  let d := degree m B
  let L := 100*B*m.size
  change ∃ rows,localSearch (checks d B) d L=some rows ∧ validLocal d L rows
  by_cases empty : (d-1)/L=0
  · refine ⟨fun _ => ∅,by simp [localSearch,empty],fun v nz low => ?_⟩
    have := card_pos.mpr nz; omega
  · have hd : 0<d := degree_pos hm hb
    have cap : d≤8*B*checks d B := by
      unfold checks
      have := Nat.mod_lt (d-1) (by positivity : 0<8*B)
      have := Nat.mod_add_div (d-1) (8*B)
      rw [Nat.mul_add,Nat.mul_one]; omega
    obtain ⟨rows,hit⟩ := local_found (TannerLocal.exists_local hb (Nat.size_pos.mpr hm) hd
      ((min_le_left ..).trans_lt (Nat.lt_size_self m)) cap)
    exact ⟨rows,by simpa [localSearch,empty] using hit,local_search_sound hit⟩

theorem shift_result {m B : ℕ} (hm : 0 < m) (hb : 0<B) :
    let l := width m B hm hb
    let d := degree m B
    let L := 100*B*m.size
    ∃ s,shiftSearch l d L=some s ∧ Biased s L := by
  dsimp only
  by_cases h : width m B hm hb=0
  · refine ⟨fun _ => zero _,by simp [shiftSearch,h],?_⟩
    intro b nz
    exact (nz (funext fun i => by have := i.isLt; omega)).elim
  · obtain ⟨s,hit⟩ := shifts_found (bias_exists hm hb)
    exact ⟨s,by simpa [shiftSearch,h] using hit,shift_search_sound hit⟩


/-- The two copies of the local checks fit the manuscript's initial row budget. -/
theorem row_budget {m B n : ℕ} (hm : 0 < m) (hb : 0<B) (hn : 0<n) (density : m≤B*n) :
    2*2^(width m B hm hb)*checks (degree m B) B ≤ 3*n := by
  let d := degree m B
  let e := width m B hm hb
  let c := checks d B
  have dpos : 0<d := degree_pos hm hb
  have round : 8*B*c ≤ d+8*B := by
    have h := Nat.div_mul_le_self (d-1) (8*B)
    dsimp [c,checks]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (8*B) ((d-1)/(8*B))]
    omega
  change 2*2^e*c ≤ 3*n
  cases h : e with
  | zero =>
    simp only [pow_zero,Nat.mul_one]
    have bound : d ≤ m := min_le_left ..
    have bn := Nat.mul_le_mul_left B hn
    apply Nat.le_of_mul_le_mul_left (c:=8*B) _ (by positivity)
    nlinarith
  | succ j =>
    have prev := Nat.find_min (enough hm hb) (show j<e by omega)
    change ¬m≤2^j*d at prev
    have wide : d=320000*B^2*m.size^3 := by
      have one : 1≤2^j := Nat.one_le_two_pow
      have larger := Nat.mul_le_mul_right d one
      dsimp only [d,degree] at *
      omega
    have far : 8*B ≤ d := by
      rw [wide]
      have gb := Nat.mul_le_mul_right B hb
      have hz : 1 ≤ m.size^3 := Nat.one_le_pow _ _ (Nat.size_pos.mpr hm)
      have hz' := Nat.mul_le_mul_left (B^2) hz
      nlinarith [Nat.zero_le (B^2*m.size^3)]
    have tight : 8*B*c≤2*d := by omega
    have scaled := Nat.mul_le_mul_left (2^j) tight
    have lower := Nat.lt_of_not_ge prev
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left (c:=8*B) _ (by positivity)
    nlinarith [Nat.zero_le (B*n)]

end
end ModeCount.TannerSearch
