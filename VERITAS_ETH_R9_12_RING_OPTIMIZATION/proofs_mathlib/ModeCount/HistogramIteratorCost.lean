import ModeCount.SourceHistogramStep
import ModeCount.PacketEntryBound

namespace ModeCount.Packet.Iterator

/-- Signed start and stop indices extracted from the Python loop normalize to
the counted ranges even for an empty or a singleton word. -/
theorem source_step_eq (w : Word) : sourceNext w = indexedNext w := by
  have hp : ((w.length : Int) - 2 + 1).toNat = w.length-1 := by omega
  have hs : ((w.length : Int) - 1 + 1).toNat = w.length := by omega
  have left (p : ℕ) : ((p : Int) + 1).toNat = p+1 := by omega
  have size (p : ℕ) : ((w.length : Int) - 1 - ((p : Int)+1) + 1).toNat = w.length-(p+1) := by omega
  simp only [sourceNext,indexedNext,atPivot,swapAt,hp,hs,left,size]

/-- Sorted multiset initialization, including zero counts. -/
def seed (digit : ℕ) : List ℕ → Word
  | [] => []
  | k :: ks => List.replicate k digit ++ seed (digit+1) ks

theorem seed_lower (d : ℕ) (ks : List ℕ) : ∀ x ∈ seed d ks, d ≤ x := by
  induction ks generalizing d with
  | nil => simp [seed]
  | cons k ks ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      rfl
    · exact le_trans (Nat.le_succ _) (ih _ _ h)

theorem seed_sorted (d : ℕ) (ks : List ℕ) : (seed d ks).Pairwise (· ≤ ·) := by
  induction ks generalizing d with
  | nil => simp [seed]
  | cons k ks ih =>
    rw [seed,List.pairwise_append]
    refine ⟨by simp,ih _,?_⟩
    intro a ha b hb
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
    exact le_trans (Nat.le_succ _) (seed_lower _ _ _ hb)

theorem seed_length (d : ℕ) (ks : List ℕ) : (seed d ks).length = ks.sum := by
  induction ks generalizing d <;> simp [seed, *]

/-- All visits made by the indexed generator, including its empty
infeasible branch. The trace is a proof object, never stored by the generator. -/
inductive SourceEmits : Word → List Word → Prop
  | last {w} : sourceNext w = none → SourceEmits w [w]
  | more {w z zs} : sourceNext w = some z → SourceEmits z zs → SourceEmits w (w :: zs)

theorem source_emits_iff {w : Word} {ws : List Word} : SourceEmits w ws ↔ Emits w ws := by
  constructor
  · intro h
    induction h with
    | last h => exact .last (((source_step_eq _).trans (indexedNext_eq _)).symm.trans h)
    | more h _ ih => exact .more (((source_step_eq _).trans (indexedNext_eq _)).symm.trans h) ih
  · intro h
    induction h with
    | last h => exact .last (((source_step_eq _).trans (indexedNext_eq _)).trans h)
    | more h _ ih => exact .more (((source_step_eq _).trans (indexedNext_eq _)).trans h) ih

def PacketTrace (rows : ℕ) (powers : List ℕ) (ws : List Word) : Prop :=
  if rows < powers.sum then ws = [] else SourceEmits (seed 0 ((rows-powers.sum) :: powers)) ws

theorem packet_trace_exists (rows : ℕ) (powers : List ℕ) : ∃ ws, PacketTrace rows powers ws := by
  unfold PacketTrace
  split
  · exact ⟨[],rfl⟩
  · obtain ⟨ws,h⟩ := terminates (seed 0 ((rows-powers.sum) :: powers))
    exact ⟨ws,source_emits_iff.mpr h⟩

theorem packet_trace_exact {rows : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) :
    ws.Nodup ∧ ∀ v, v ∈ ws ↔ powers.sum ≤ rows ∧
      (seed 0 ((rows-powers.sum) :: powers)).Perm v := by
  unfold PacketTrace at run
  split at run
  next h =>
    subst ws
    simp [Nat.not_le_of_lt h]
  next h =>
    obtain ⟨order,mem⟩ := emits_spec (source_emits_iff.mp run)
    refine ⟨order.imp (fun l => ne_of_lt l),fun v => (mem v).trans ?_⟩
    constructor
    · exact fun ⟨p,_⟩ => ⟨by omega,p⟩
    · rintro ⟨_,p⟩
      exact ⟨p,minimum_word (seed_sorted ..) p⟩

/-- Number of inspected digits in a descending seek, including the successful
comparison when the loop stops before exhausting the index range. -/
def seekTests (skip : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => 1 + if skip j then seekTests skip j else 0

private theorem seek_bound (skip : ℕ → Bool) (n : ℕ) : seekTests skip n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seekTests]
    split <;> omega

def swapCount : ℕ → ℕ
  | 0 | 1 => 0
  | n+2 => 1 + swapCount n

private theorem swaps_bound (n : ℕ) : 2*swapCount n ≤ n := by
  match n with
  | 0 | 1 => decide
  | n+2 =>
    have ih := swaps_bound n
    rw [swapCount]
    omega

/-- Cost units count digit comparisons, pair exchanges, output tuple slots
copied, and row scalar operations. Scalar multiplication/addition are each
one operation here; their bit costs depend on the creation ring. -/
def wordWork (w : Word) : ℕ :=
  let pskip := fun i => decide (digit w i ≥ digit w (i+1))
  let n := w.length
  n + (n+1) + seekTests pskip (n-1) +
    match seek pskip (n-1) with
    | none => 0
    | some p => seekTests (fun i => decide (digit w i ≤ digit w p)) n + 1 + swapCount (n-(p+1))

theorem word_work_bound (w : Word) : wordWork w ≤ 5*w.length + 2 := by
  unfold wordWork
  dsimp only
  have piv := seek_bound (fun i => decide (digit w i ≥ digit w (i+1))) (w.length-1)
  split
  · omega
  next p _ =>
    have sec := seek_bound (fun i => decide (digit w i ≤ digit w p)) w.length
    have sw := swaps_bound (w.length-(p+1))
    have nsw : swapCount (w.length-(p+1)) ≤ w.length := by omega
    have paid := Nat.add_le_add (Nat.add_le_add_right sec 1) nsw
    exact (Nat.add_le_add_left paid _).trans (by omega)

theorem emitted_length {rows : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) (w : Word) (hw : w ∈ ws) : w.length = rows := by
  obtain ⟨feasible,perm⟩ := ((packet_trace_exact run).2 w).mp hw
  have eq := perm.length_eq
  rw [seed_length,List.sum_cons] at eq
  omega

/-- The exponential factor pays only for distinct assignments in the histogram.
There is one additional constant-size outer product after this loop. -/
theorem packet_work_bound {rows : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) :
    (ws.map wordWork).sum ≤ ws.length * (5*rows+2) := by
  have lengths := emitted_length run
  clear run
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := word_work_bound w
    rw [lengths _ List.mem_cons_self] at hw
    have rest := ih (fun v hv => lengths v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hw rest).trans_eq (Nat.add_comm ..)


theorem trace_fiber {rows : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) (fits : powers.sum ≤ rows) :
    ws.toFinset = (seed 0 ((rows-powers.sum) :: powers)).permutations.toFinset := by
  ext v
  rw [List.mem_toFinset,List.mem_toFinset,(packet_trace_exact run).2,List.mem_permutations]
  exact ⟨fun h => h.2.symm,fun p => ⟨fits,p.symm⟩⟩

theorem trace_length_le {rows : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) : ws.length ≤ rows.factorial := by
  by_cases fits : powers.sum ≤ rows
  · rw [← List.toFinset_card_of_nodup (packet_trace_exact run).1,trace_fiber run fits]
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_permutations,seed_length,List.sum_cons,Nat.sub_add_cancel fits]
  · have eq : ws = [] := by simpa [PacketTrace,Nat.lt_of_not_ge fits] using run
    simp [eq]

/-- The scheduled exponential allowance bounds the enumeration actually visited
by the indexed loops, including their final unsuccessful pivot scan. -/
theorem scheduled_visit_count {rows lam d s : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) (hl : 64 ≤ lam)
    (low : 2^(lam-1) ≤ s) (high : s ≤ 2^lam) (width : rows ≤ 2^aSched lam d) :
    (ws.length:ℝ) ≤ Real.exp ((s:ℝ)/Real.sqrt lam) := by
  let L := 2^aSched lam d
  have small : L^1000 ≤ s := scheduled_packet_width lam d s low
  have ls := (Nat.le_self_pow (n:=1000) (by decide) L).trans small
  have bits : s+1 < 2^((s+1).log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have count := (trace_length_le run).trans (Nat.factorial_le_pow rows)
  have bound : ws.length ≤ 2^(L*((s+1).log2+1)) := by
    rw [Nat.mul_comm L,pow_mul]
    exact (count.trans (Nat.pow_le_pow_left (by omega) rows)).trans
      (Nat.pow_le_pow_right (by positivity) width)
  exact (show (ws.length:ℝ) ≤ (2:ℝ)^(L*((s+1).log2+1)) by exact_mod_cast bound).trans
      (natPow_le_exp (by omega) low (entry_exponent_le small high hl ((Nat.two_pow_pos _).trans_le low)))

/-- The full traversal pays a linear operation allowance per visited word. -/
theorem scheduled_packet_work {rows lam d s : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) (hl : 64 ≤ lam)
    (low : 2^(lam-1) ≤ s) (high : s ≤ 2^lam) (width : rows ≤ 2^aSched lam d) :
    ((ws.map wordWork).sum : ℝ) ≤ (5*(rows:ℝ)+2)*Real.exp ((s:ℝ)/Real.sqrt lam) := by
  have realCount := scheduled_visit_count run hl low high width
  calc _ ≤ (ws.length:ℝ)*(5*rows+2) := by exact_mod_cast packet_work_bound run
       _ = _ := mul_comm _ _
       _ ≤ _ := mul_le_mul_of_nonneg_left realCount (by positivity)

/-- At the yield boundary the mutable word and its tuple copy can coexist
with the caller's previous tuple. This counts digit slots held by these three
words on a streaming consumer, including the peak during handoff. -/
theorem yield_digit_slots {rows : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace rows powers ws) {current previous : Word}
    (hc : current ∈ ws) (hp : previous ∈ ws) :
    current.length + current.length + previous.length = 3*rows := by
  rw [emitted_length run _ hc,emitted_length run _ hp]
  omega

end ModeCount.Packet.Iterator
