import Mathlib.Data.List.Lex
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card

/-! The two right-to-left scans and the swap/reverse in the packet word iterator.
The cursor is represented by a reversed unread prefix and a descending suffix.
The reversed suffix puts the successor scan in read order. -/
namespace ModeCount.Packet.Iterator

abbrev Word := List ℕ

theorem minimum_word {w v : Word} (h : w.Pairwise (· ≤ ·)) (p : w.Perm v) :
    w ≤ v := by
  induction w generalizing v with
  | nil => rw [p.symm.eq_nil]
  | cons a l ih =>
    cases v with
    | nil => have := p.length_eq; simp at this
    | cons b m =>
      have hb := p.mem_iff.mpr (List.mem_cons_self (a:=b) (l:=m))
      rcases List.mem_cons.mp hb with eq | mem
      · subst b
        exact List.cons_le_cons _ ( ih (List.pairwise_cons.mp h).2 p.cons_inv)
      · have le := (List.pairwise_cons.mp h).1 b mem
        rcases lt_or_eq_of_le le with lt | rfl
        · exact le_of_lt (List.cons_lt_cons_iff.mpr (.inl lt))
        · exact List.cons_le_cons _ ( ih (List.pairwise_cons.mp h).2 p.cons_inv)

private theorem maximum_word {w v : Word} (h : w.Pairwise (· ≥ ·)) (p : w.Perm v) :
    v ≤ w := by
  induction w generalizing v with
  | nil => rw [p.symm.eq_nil]
  | cons a l ih =>
    cases v with
    | nil => have := p.length_eq; simp at this
    | cons b m =>
      have hb := p.mem_iff.mpr (List.mem_cons_self (a:=b) (l:=m))
      by_cases eq : b = a
      · subst b
        exact List.cons_le_cons _ ( ih (List.pairwise_cons.mp h).2 p.cons_inv)
      · have mem := (List.mem_cons.mp hb).resolve_left eq
        exact le_of_lt (List.cons_lt_cons_iff.mpr (.inl (lt_of_le_of_ne ((List.pairwise_cons.mp h).1 b mem) eq)))

/-- First digit strictly greater than the pivot in the right-to-left suffix
scan. Replace that occurrence by the pivot. The output tail is already reversed. -/
def replaceGreater (pivot : ℕ) : Word → Option (ℕ × Word)
  | [] => none
  | a :: l => if pivot < a then some (a, pivot :: l)
               else (replaceGreater pivot l).map fun (b, m) => (b, a :: m)

private theorem replace_spec (x : ℕ) (l : Word) (asc : l.Pairwise (· ≤ ·)) :
    match replaceGreater x l with
    | none => ∀ a ∈ l, a ≤ x
    | some (y,m) => x < y ∧ (y :: m).Perm (x :: l) ∧ m.Pairwise (· ≤ ·) ∧
        ∀ a ∈ l, x < a → y ≤ a := by
  induction l with
  | nil => simp [replaceGreater]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp asc
    by_cases h : x < a
    · simp only [replaceGreater, h, ↓reduceIte]
      refine ⟨True.intro, List.Perm.swap .., List.pairwise_cons.mpr ⟨fun b hb => le_trans h.le (ha b hb), hl⟩, ?_⟩
      intro b hb _
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact ha _ hb
    · simp only [replaceGreater, h, ↓reduceIte]
      specialize ih hl
      cases he : replaceGreater x l with
      | none =>
        rw [he] at ih
        intro b hb
        rcases List.mem_cons.mp hb with rfl | mem
        · exact le_of_not_gt h
        · exact ih b mem
      | some pair =>
        rcases pair with ⟨y,m⟩
        rw [he] at ih
        obtain ⟨hxy,pm,hm,hmin⟩ := ih
        refine ⟨hxy, (List.Perm.swap ..).trans ((pm.cons a).trans (List.Perm.swap ..)), ?_, ?_⟩
        · apply List.pairwise_cons.mpr
          refine ⟨?_,hm⟩
          intro b hb
          have mem := pm.mem_iff.mp (List.mem_cons_of_mem y hb)
          rcases List.mem_cons.mp mem with rfl | mem
          · exact le_of_not_gt h
          · exact ha _ mem
        · intro b hb hxb
          rcases List.mem_cons.mp hb with rfl | mem
          · contradiction
          · exact hmin b mem hxb

/-- A successful step gives the immediate next word in its permutation fiber.
Stopping certifies that the current word is maximal. -/
def StepSpec (w : Word) : Option Word → Prop
  | none => ∀ v, w.Perm v → v ≤ w
  | some z => w.Perm z ∧ w < z ∧ ∀ v, w.Perm v → w < v → z ≤ v

private theorem pivot_step {x y : ℕ} {d m : Word} (down : d.Pairwise (· ≥ ·))
    (lt : x < y) (perm : (y :: m).Perm (x :: d)) (up : m.Pairwise (· ≤ ·))
    (small : ∀ b ∈ d, x < b → y ≤ b) : StepSpec (x :: d) (some (y :: m)) := by
  refine ⟨perm.symm, List.cons_lt_cons_iff.mpr (.inl lt), ?_⟩
  intro v pv hv
  cases v with
  | nil => have := pv.length_eq; simp at this
  | cons b tail =>
    rcases List.cons_lt_cons_iff.mp hv with hxb | ⟨rfl,h⟩
    · have mem := pv.mem_iff.mpr (List.mem_cons_self (a:=b) (l:=tail))
      have hyb := small b ((List.mem_cons.mp mem).resolve_left (ne_of_gt hxb)) hxb
      rcases lt_or_eq_of_le hyb with h | rfl
      · exact le_of_lt (List.cons_lt_cons_iff.mpr (.inl h))
      · exact List.cons_le_cons _ (minimum_word up (perm.trans pv).cons_inv)
    · exact False.elim ((not_lt_of_ge (maximum_word down pv.cons_inv)) h)

private theorem prefix_step (p : Word) {w z : Word} (hs : StepSpec w (some z)) :
    StepSpec (p ++ w) (some (p ++ z)) := by
  induction p with
  | nil => exact hs
  | cons a p ih =>
    obtain ⟨hp,hlt,hnext⟩ := ih
    refine ⟨hp.cons a, List.cons_lt_cons_self.mpr hlt, ?_⟩
    intro v pv hv
    cases v with
    | nil => have := pv.length_eq; simp at this
    | cons b tail =>
      rcases List.cons_lt_cons_iff.mp hv with h | ⟨rfl,h⟩
      · exact le_of_lt (List.cons_lt_cons_iff.mpr (.inl h))
      · exact List.cons_le_cons _ (hnext _ pv.cons_inv h)

/-- Rightmost ascent search. As in the array code, descending equal digits
are skipped. Once an ascent is found, exchange and reverse its suffix. -/
def scan (pending : Word) (top : ℕ) (suffix : Word) : Option Word :=
  match pending with
  | [] => none
  | x :: p =>
    if top ≤ x then scan p x (top :: suffix)
    else (replaceGreater x (top :: suffix).reverse).map fun (y,m) => p.reverse ++ y :: m

theorem scan_correct (pending : Word) (top : ℕ) (d : Word) (hd : (top :: d).Pairwise (· ≥ ·)) :
    StepSpec (pending.reverse ++ top :: d) (scan pending top d) := by
  induction pending generalizing top d with
  | nil => exact fun _ hp => maximum_word hd hp
  | cons x p ih =>
    rw [scan, List.reverse_cons, List.append_assoc, List.singleton_append]
    split
    next hx =>
      apply ih
      apply List.pairwise_cons.mpr
      refine ⟨?_,hd⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact hx
      · exact le_trans ((List.pairwise_cons.mp hd).1 b mem) hx
    next hx =>
      have rev : (top :: d).reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hd
      have sp := replace_spec x _ rev
      cases he : replaceGreater x (top :: d).reverse with
      | none =>
        rw [he] at sp
        exact False.elim (hx (sp top (by simp)))
      | some pair =>
        rcases pair with ⟨y,m⟩
        rw [he] at sp
        obtain ⟨lt,perm,up,small⟩ := sp
        exact prefix_step p.reverse (pivot_step hd lt (perm.trans ((List.reverse_perm _).cons x)) up
          (fun b hb => small b (List.mem_reverse.mpr hb)))

def nextWord (w : Word) : Option Word :=
  match w.reverse with
  | [] => none
  | a :: p => scan p a []

theorem nextWord_correct (w : Word) : StepSpec w (nextWord w) := by
  cases he : w.reverse with
  | nil =>
    have hw : w = [] := List.reverse_eq_nil_iff.mp he
    subst w
    exact fun _ hp => by rw [hp.symm.eq_nil]
  | cons a p =>
    have hw := congrArg List.reverse he
    simp only [List.reverse_reverse,List.reverse_cons] at hw
    unfold nextWord
    rw [he,hw]
    exact scan_correct p a [] (by simp)

/-- Specification-only finite set for the termination argument. The iterator
never constructs this set. -/
private def later (w : Word) := w.permutations.toFinset.filter (w < ·)

private theorem mem_later {v w : Word} : v ∈ later w ↔ w.Perm v ∧ w < v := by
  simp only [later,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  exact and_congr ⟨List.Perm.symm,List.Perm.symm⟩ Iff.rfl

private theorem later_decreases {w z : Word} (hs : nextWord w = some z) :
    (later z).card < (later w).card := by
  obtain ⟨hp,hlt,_⟩ := hs ▸ nextWord_correct w
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨z,mem_later.mpr ⟨hp,hlt⟩,fun hz => lt_irrefl z (mem_later.mp hz).2⟩
  · intro v hv
    obtain ⟨pv,lv⟩ := mem_later.mp hv
    exact mem_later.mpr ⟨hp.trans pv,hlt.trans lv⟩

/-- A complete yield trace, used as a mathematical value only. -/
inductive Emits : Word → List Word → Prop
  | last {w} : nextWord w = none → Emits w [w]
  | more {w z zs} : nextWord w = some z → Emits z zs → Emits w (w :: zs)

theorem terminates (w : Word) : ∃ ws, Emits w ws := by
  cases h : nextWord w with
  | none => exact ⟨[w],.last h⟩
  | some z =>
    have decrease := later_decreases h
    obtain ⟨zs,hzs⟩ := terminates z
    exact ⟨w :: zs,.more h hzs⟩
termination_by (later w).card

theorem emits_spec {w : Word} {ws : List Word} (run : Emits w ws) :
    ws.Pairwise (· < ·) ∧ ∀ v, v ∈ ws ↔ w.Perm v ∧ w ≤ v := by
  induction run with
  | @last w h =>
    have top : StepSpec w none := h ▸ nextWord_correct w
    refine ⟨by simp,fun v => ?_⟩
    simp only [List.mem_singleton]
    exact ⟨fun eq => eq ▸ ⟨.refl _,le_rfl⟩, fun ⟨p,l⟩ => le_antisymm (top v p) l⟩
  | @more w z zs h _ ih =>
    obtain ⟨p,lt,least⟩ := h ▸ nextWord_correct w
    refine ⟨List.pairwise_cons.mpr ⟨fun v hv => lt_of_lt_of_le lt ((ih.2 v).mp hv).2,ih.1⟩,?_⟩
    intro v
    rw [List.mem_cons,ih.2]
    constructor
    · rintro (rfl | ⟨pv,le⟩)
      · exact ⟨.refl _,le_rfl⟩
      · exact ⟨p.trans pv,le_trans lt.le le⟩
    · rintro ⟨pv,le⟩
      rcases lt_or_eq_of_le le with lv | rfl
      · exact .inr ⟨p.symm.trans pv,least v pv lv⟩
      · exact .inl rfl

/-- Starting from sorted digits, every distinct permutation occurs exactly
once, including the sole empty word when a packet has no rows. -/
theorem complete {w : Word} (asc : w.Pairwise (· ≤ ·)) :
    ∃ ws, Emits w ws ∧ ws.Nodup ∧ ∀ v, v ∈ ws ↔ w.Perm v := by
  obtain ⟨ws,run⟩ := terminates w
  obtain ⟨order,mem⟩ := emits_spec run
  exact ⟨ws,run,order.imp (fun h => ne_of_lt h),
    fun v => (mem v).trans ⟨And.left, fun p => ⟨p,minimum_word asc p⟩⟩⟩

/-- Digits are read at natural array indices. The proofs below identify the digit
at every accessed index with an element in the array. -/
def digit (w : Word) (i : ℕ) := (w[i]?).getD 0

def swapAt (w : Word) (i j : ℕ) : Word :=
  (w.set i (digit w j)).set j (digit w i)

/-- The interval has left endpoint i and length n. Each iteration exchanges
its endpoints and moves both endpoints inward. -/
def reverseLoop (w : Word) (i : ℕ) : ℕ → Word
  | 0 | 1 => w
  | n+2 => reverseLoop (swapAt w i (i+n+1)) (i+1) n

private theorem read_cut (pre : Word) (a : ℕ) (post : Word) :
    digit (pre ++ a :: post) pre.length = a := by
  simp [digit]

private theorem swap_cuts (pre mid post : Word) (a b : ℕ) :
    swapAt (pre ++ a :: (mid ++ b :: post)) pre.length (pre.length+1+mid.length) =
      pre ++ b :: (mid ++ a :: post) := by
  let left := pre ++ a :: mid
  have hleft : left.length = pre.length+1+mid.length := by simp [left]; omega
  have readB := read_cut left b post
  rw [hleft] at readB
  simp only [left,List.append_assoc,List.cons_append] at readB
  rw [swapAt,readB,read_cut]
  simp [List.set_append_right,Nat.add_comm,Nat.add_left_comm]

theorem reverse_interval (pre mid post : Word) :
    reverseLoop (pre ++ (mid ++ post)) pre.length mid.length = pre ++ (mid.reverse ++ post) := by
  induction mid using List.bidirectionalRecOn generalizing pre post with
  | H0 => simp [reverseLoop]
  | H1 a => simp [reverseLoop]
  | Hn a m b ih =>
    have len : (a :: (m ++ [b])).length = m.length+2 := by simp
    simp only [len,reverseLoop,List.cons_append,List.append_assoc]
    rw [show pre.length+m.length+1 = pre.length+1+m.length by omega,swap_cuts]
    have inner := ih (pre ++ [b]) (a :: post)
    simpa [List.append_assoc] using inner

/-- Descending array-index scan. The argument is one plus the next index;
zero represents the signed -1 stopping state in the Python pivot loop. -/
def seek (skip : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | j+1 => if skip j then seek skip j else some j

def atPivot (w : Word) (p : ℕ) : Option Word := do
  let j ← seek (fun i => decide (digit w i ≤ digit w p)) w.length
  return reverseLoop (swapAt w p j) (p+1) (w.length-(p+1))

def indexedNext (w : Word) : Option Word := do
  let p ← seek (fun i => decide (digit w i ≥ digit w (i+1))) (w.length-1)
  atPivot w p

private theorem seek_cut (skip : ℕ → Bool) (j k : ℕ) (stop : skip j = false)
    (after : ∀ t < k, skip (j+1+t) = true) : seek skip (j+1+k) = some j := by
  induction k with
  | zero => simp [seek,stop]
  | succ k ih =>
    change (if skip (j+1+k) then seek skip (j+1+k) else some (j+1+k)) = some j
    rw [after k (Nat.lt_succ_self _)]
    exact ih fun t ht => after t (Nat.lt_succ_of_lt ht)

private theorem pivot_cut (p hi lo : Word) (x y : ℕ) (hxy : x < y) (small : ∀ b ∈ lo, b ≤ x) :
    atPivot (p ++ x :: (hi ++ y :: lo)) p.length =
      some (p ++ y :: (hi ++ x :: lo).reverse) := by
  let w := p ++ x :: (hi ++ y :: lo)
  let j := p.length+1+hi.length
  have hx : digit w p.length = x := read_cut ..
  have hy : digit w j = y := by
    have h := read_cut (p ++ x :: hi) y lo
    simpa [w,j,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have len : w.length = j+1+lo.length := by simp [w,j]; omega
  have hit : seek (fun i => decide (digit w i ≤ digit w p.length)) w.length = some j := by
    rw [len]
    apply seek_cut
    · simp [hx,hy,hxy.not_ge]
    · intro t ht
      have split : w = (p ++ x :: (hi ++ [y])) ++ lo := by simp [w,List.append_assoc]
      have plen : (p ++ x :: (hi ++ [y])).length = j+1 := by simp [j]; omega
      have val : digit w (j+1+t) = lo[t] := by
        rw [digit,split,List.getElem?_append_right (by omega : (p ++ x :: (hi ++ [y])).length ≤ j+1+t),plen]
        simp [ht]
      simp [val,hx,small _ (List.getElem_mem ht)]
  change (seek _ w.length).bind _ = _
  rw [hit]
  change some (reverseLoop (swapAt _ _ _) _ _) = _
  rw [show swapAt w p.length j = _ from swap_cuts p hi lo x y]
  have tailLen : w.length - (p.length+1) = (hi ++ x :: lo).length := by simp [w]; omega
  rw [tailLen]
  have rev := reverse_interval (p ++ [y]) (hi ++ x :: lo) []
  simpa [List.append_assoc] using congrArg some rev

private theorem replace_split {x y : ℕ} {l m : Word} (h : replaceGreater x l = some (y,m)) :
    ∃ lo hi, l = lo ++ y :: hi ∧ m = lo ++ x :: hi ∧ x < y ∧ ∀ b ∈ lo, b ≤ x := by
  induction l generalizing m with
  | nil => simp [replaceGreater] at h
  | cons a l ih =>
    by_cases ha : x < a
    · simp [replaceGreater,ha] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨[],l,rfl,rfl,ha,by simp⟩
    · cases he : replaceGreater x l with
      | none => simp [replaceGreater,ha,he] at h
      | some pair =>
        obtain ⟨b,z⟩ := pair
        simp [replaceGreater,ha,he] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨lo,hi,hl,hz,hy,small⟩ := ih he
        refine ⟨a :: lo,hi,by simp [hl],by simp [hz],hy,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_of_not_gt ha
        · exact small _ hc

private theorem index_scan_eq (pending : Word) (top : ℕ) (d : Word) (hd : (top :: d).Pairwise (· ≥ ·)) :
    let w := pending.reverse ++ top :: d
    (seek (fun i => decide (digit w i ≥ digit w (i+1))) pending.length).bind (atPivot w) =
      scan pending top d := by
  dsimp only
  induction pending generalizing top d with
  | nil => rfl
  | cons x p ih =>
    let w := p.reverse ++ x :: top :: d
    have hx : digit w p.length = x := by simpa [w] using read_cut p.reverse x (top :: d)
    have ht : digit w (p.length+1) = top := by
      simpa [w,List.append_assoc] using read_cut (p.reverse ++ [x]) top d
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,seek,scan]
    change Option.bind (if decide (digit w p.length ≥ digit w (p.length+1)) then _ else _) (atPivot w) = _
    rw [hx,ht]
    by_cases h : top ≤ x
    · simp only [h,decide_true,↓reduceIte]
      apply ih
      exact List.pairwise_cons.mpr ⟨fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ h)
        (fun m => le_trans ((List.pairwise_cons.mp hd).1 b m) h), hd⟩
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,Option.bind_some]
      have sp := replace_spec x _ (List.pairwise_reverse.mpr hd : (top :: d).reverse.Pairwise (· ≤ ·))
      cases he : replaceGreater x (top :: d).reverse with
      | none =>
        rw [he] at sp
        exact False.elim (h (sp top (by simp)))
      | some pair =>
        obtain ⟨y,m⟩ := pair
        obtain ⟨lo,hi,eq,tailEq,lt,small⟩ := replace_split he
        have old := congrArg List.reverse eq
        simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
          List.singleton_append,List.reverse_nil,List.nil_append] at old
        rw [List.reverse_cons] at he
        rw [he]
        change atPivot w p.length = some (p.reverse ++ y :: m)
        dsimp only [w]
        rw [old,tailEq]
        simpa [List.append_assoc] using pivot_cut p.reverse hi.reverse lo.reverse x y lt
          (fun b hb => small b (List.mem_reverse.mp hb))

/-- The actual index limits, both right-to-left scans, the simultaneous swap,
and the moving endpoints of the suffix loop implement the proved successor. -/
theorem indexedNext_eq (w : Word) : indexedNext w = nextWord w := by
  cases he : w.reverse with
  | nil =>
    have hw := List.reverse_eq_nil_iff.mp he
    subst w
    rfl
  | cons a p =>
    have hw := congrArg List.reverse he
    simp only [List.reverse_reverse,List.reverse_cons] at hw
    unfold indexedNext nextWord
    rw [he,hw]
    simpa using index_scan_eq p a [] (by simp)

end ModeCount.Packet.Iterator
