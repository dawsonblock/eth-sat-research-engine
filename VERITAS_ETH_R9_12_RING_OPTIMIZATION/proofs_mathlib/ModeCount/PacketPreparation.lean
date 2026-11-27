import ModeCount.PreparationExpressions
import ModeCount.SourceEntryDenominator
import ModeCount.SourceEntryExpressions
import ModeCount.SourceMoment
import ModeCount.HistogramIteratorSum

/-! The default manuscript kernel and packet entry preparation at creation precision. -/
namespace ModeCount.PacketPreparation
open Finset SourceEntry Packet.Iterator
open scoped Classical
variable {A : Type*} [CommRing A]

def newton (u : A) : ℕ → A
  | 0 => 1
  | k+1 => PreparationExpr.newtonStep u (newton u k)

theorem newton_error (u : A) (k : ℕ) :
    1-u*newton u k = (1-u)^(2^k) := by
  induction k with
  | zero => simp [newton]
  | succ k ih =>
    rw [newton,PreparationExpr.newtonStep,pow_succ (2:ℕ),pow_mul,← ih]
    ring

/-- The check in the concrete crossing inverse succeeds even at p=1. -/
theorem inverse_terminates (p : ℕ) (u : A) (char : (2:A)^p=0)
    (principal : (2:A) ∣ 1-u) : u*newton u (PreparationExpr.rounds p)=1 := by
  obtain ⟨v,hv⟩ := principal
  have enough : p ≤ 2^(PreparationExpr.rounds p) := by
    have := Nat.lt_size_self (p-1)
    unfold PreparationExpr.rounds
    omega
  have vanishes : (2:A)^(2^(PreparationExpr.rounds p)) = 0 := by
    rw [← Nat.add_sub_of_le enough, pow_add, char, zero_mul]
  have h := newton_error u (PreparationExpr.rounds p)
  rw [hv,mul_pow,vanishes,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

private theorem grid_small (a : ℕ) {t d : ℤ} (ht : t ∈ (Ico (-(2:ℤ)^a) (2^a)))
    (hd : d ∈ (Ico (-(2:ℤ)^a) (2^a))) : (t-d).natAbs < 2^(a+1) := by
  rw [mem_Ico] at ht hd
  have h : |t-d| < (2:ℤ)^(a+1) := by rw [abs_lt,pow_succ]; omega
  exact Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using h)

/-- An odd unshifted quotient plus an even shift is 1 modulo 2,
including negative input differences. -/
theorem crossing_principal (K : ℕ) (t d : ℤ) (z : A) (nonzero : t-d ≠ 0)
    (small : (t-d).natAbs < 2^K) : (2:A) ∣ 1-loopFactor K t d z := by
  obtain ⟨j,hj⟩ := odd_oddPart nonzero
  have hv := val2_lt nonzero small
  rw [loopFactor_eq _ _ _ _ small,Normalized.factor,ite_eq_right (by omega : d≠t),hj]
  rw [show K-val2 (t-d) = (K-val2 (t-d)-1)+1 by omega, pow_succ]
  push_cast
  refine ⟨-(j:A) - 2^(K-val2 (t-d)-1)*z,?_⟩
  ring

structure Point (A : Type*) where
  a : ℕ
  i : ℕ
  p : ℕ
  t : ℤ
  z : A
  invOdd : A

structure Mode where
  tile : ℕ
  exponent : ℕ
  power : ℕ

abbrev Port := ℕ × Bool

def grid (q : Point A) := Ico (-(2:ℤ)^q.a) (2^q.a)
def offset (x y : ℕ) : ℤ := (y:ℤ)-x

def value (q : Point A) (x y : ℕ) : A :=
  kernelLoop (SourceEntry.roots q.a) (q.a+1) q.p q.t (offset x y) q.z q.invOdd

noncomputable def exactValue (q : Point A) (x y : ℕ) : A :=
  Normalized.value (grid q) (q.a+1) q.t (offset x y) q.z q.invOdd

private theorem value_exact (q : Point A) (x y : ℕ) (char : (2:A)^q.p=0)
    (ht : q.t ∈ grid q) : value q x y = exactValue q x y := by
  have hn : (SourceEntry.roots q.a).Nodup := by
    unfold SourceEntry.roots
    apply List.Nodup.map _ List.nodup_range
    intro i j h
    dsimp at h
    omega
  rw [value,kernelLoop_eq _ hn _ _ _ _ _ _ char, exactValue, grid, roots_grid]
  intro s hs
  apply grid_small q.a ht
  simpa [grid,roots_grid] using List.mem_toFinset.mpr hs

def modeValue (q : Point A) (x : ℕ) (m : Mode) : A :=
  let d := offset x m.tile
  let unit := loopFactor (q.a+1) q.t d q.z
  SourceEntryKernelExpr.mode (value q x m.tile)
    (SourceEntryKernelExpr.ratio ((2:A)^(q.i+1-val2 (q.t-d)))
      (newton unit (PreparationExpr.rounds q.p))) m.exponent

noncomputable def exactMode (q : Point A) (x : ℕ) (m : Mode) : A :=
  let d := offset x m.tile
  exactValue q x m.tile * ((2:A)^(q.i+1-val2 (q.t-d)) *
    Ring.inverse (Normalized.factor (q.a+1) q.t d q.z))^m.exponent

theorem mode_exact (q : Point A) (x : ℕ) (m : Mode) (char : (2:A)^q.p=0)
    (ht : q.t ∈ grid q) (hd : offset x m.tile ∈ grid q) (cross : q.t-offset x m.tile ≠ 0) :
    modeValue q x m = exactMode q x m := by
  apply kernel_grid_mode _ _ _ _ _ _ _ _ _ char ht hd
  exact inverse_terminates _ _ char (crossing_principal _ _ _ _ cross (grid_small _ ht hd))

def source (q : Point A) (cols : List Port) (modes : List Mode) : A :=
  modes.foldl (fun acc m => PreparationExpr.accumulateSource acc
    (SourceMoment.loop m.tile (2^(q.i+1)) m.exponent q.p cols 0 : A) m.power) 1

def exactSource (q : Point A) (cols : List Port) (modes : List Mode) : A :=
  (modes.map fun m => (SourceMoment.moment cols m.tile (2^(q.i+1)) m.exponent : A)^m.power).prod

theorem source_exact (q : Point A) (cols : List Port) (modes : List Mode) (char : (2:A)^q.p=0) :
    source q cols modes = exactSource q cols modes := by
  have modEq (v : ℕ) : ((v%(2^q.p) : ℕ) : A)=(v:A) := by
    have h := congrArg (fun n : ℕ => (n:A)) (Nat.mod_add_div v (2^q.p))
    simpa [Nat.cast_add,Nat.cast_mul,char] using h
  have fold (ms : List Mode) (init : A) :
      ms.foldl (fun acc m => PreparationExpr.accumulateSource acc
        (SourceMoment.loop m.tile (2^(q.i+1)) m.exponent q.p cols 0 : A) m.power) init =
        init*exactSource q cols ms := by
    induction ms generalizing init with
    | nil => simp [exactSource]
    | cons m ms ih =>
      rw [List.foldl_cons,ih,PreparationExpr.accumulateSource,SourceMoment.loop_correct _ _ _ _ _ _ (Nat.two_pow_pos _)]
      simp [exactSource,modEq,mul_assoc]
  simpa [source] using fold modes 1

def localSum (q : Point A) (x : ℕ) (cols : List Port) : A :=
  cols.foldl (fun acc c => if c.2 then PreparationExpr.accumulateColumn acc (value q x c.1) else acc) 0

noncomputable def exactLocal (q : Point A) (x : ℕ) (cols : List Port) : A :=
  (cols.map fun c => if c.2 then exactValue q x c.1 else 0).sum

private theorem local_exact (q : Point A) (x : ℕ) (cols : List Port) (char : (2:A)^q.p=0)
    (ht : q.t ∈ grid q) : localSum q x cols = exactLocal q x cols := by
  have fold (cs : List Port) (init : A) : cs.foldl
      (fun acc c => if c.2 then PreparationExpr.accumulateColumn acc (value q x c.1) else acc) init =
      init + exactLocal q x cs := by
    induction cs generalizing init with
    | nil => simp [exactLocal]
    | cons c cs ih =>
      rw [List.foldl_cons,ih]
      cases h : c.2 <;> simp [h,exactLocal,PreparationExpr.accumulateColumn,value_exact q _ _ char ht,add_assoc]
  simpa [localSum] using fold cols 0

def makeRow (q : Point A) (cols : List Port) (target : List Mode) (row : Port) : List A :=
  SourceEntryExpr.constant row.2 (localSum q row.1 cols) ::
    target.map (fun m => SourceEntryExpr.signedTerm row.2 (modeValue q row.1 m))

noncomputable def exactRow (q : Point A) (cols : List Port) (target : List Mode) (row : Port) : List A :=
  (if row.2 then exactLocal q row.1 cols else 1-exactLocal q row.1 cols) ::
    target.map (fun m => if row.2 then exactMode q row.1 m else -(exactMode q row.1 m))

theorem table_exact (q : Point A) (rows cols : List Port) (target : List Mode)
    (char : (2:A)^q.p=0) (ht : q.t ∈ grid q)
    (legal : ∀ row ∈ rows, ∀ m ∈ target, offset row.1 m.tile ∈ grid q ∧ q.t-offset row.1 m.tile ≠ 0) :
    rows.map (makeRow q cols target) = rows.map (exactRow q cols target) := by
  apply List.map_congr_left
  intro row hr
  simp only [makeRow,exactRow,SourceEntryExpr.constant,SourceEntryExpr.signedTerm,local_exact q _ _ char ht,List.cons.injEq,true_and]
  apply List.map_congr_left
  intro m hm
  obtain ⟨hd,hc⟩ := legal row hr m hm
  rw [mode_exact q _ _ char ht hd hc]

def cell (table : List (List A)) (row tag : ℕ) : A := (table.getD row []).getD tag 0

/-- Creation-precision scalar before embedding, with the same order of early
returns as PacketTensor.entry. The emitted words are supplied by PacketTrace. -/
def entry (q : Point A) (rows cols : List Port) (target sourced : List Mode)
    (ws : List Word) [DecidableEq A] : A :=
  if rows.length < (target.map Mode.power).sum then 0 else
  let src := source q cols sourced
  if src = 0 then 0 else
    let table := rows.map (makeRow q cols target)
    SourceEntryExpr.finish (ws.map (fun w =>
      ∏ i : Fin rows.length, cell table i.val (digit w i.val))).sum src

/-- The right hand side uses mathematical moments and normalized Cauchy
entries at the node. The actual table is constructed on the left. -/
theorem entry_exact (q : Point A) (rows cols : List Port) (target sourced : List Mode)
    (ws : List Word) [DecidableEq A] (run : PacketTrace rows.length (target.map Mode.power) ws)
    (char : (2:A)^q.p=0) (ht : q.t ∈ grid q)
    (legal : ∀ row ∈ rows, ∀ m ∈ target, offset row.1 m.tile ∈ grid q ∧ q.t-offset row.1 m.tile ≠ 0) :
    let ps := target.map Mode.power
    let a := fun (i : Fin rows.length) (j : ℕ) => (exactRow q cols target rows[i]).getD j 0
    entry q rows cols target sourced ws =
      (∏ i : Fin rows.length, ∑ j : Fin (ps.length+1),
        MvPolynomial.monomial (digitDegree j) (a i j.val) : MvPolynomial (Fin ps.length) A).coeff
        (Finsupp.equivFunOnFinite.symm (fun z : Fin ps.length => ps[z.val])) * exactSource q cols sourced := by
  dsimp only
  rw [← affine_coefficient _ (fun (i : Fin rows.length) (j : ℕ) => (exactRow q cols target rows[i]).getD j 0) run]
  unfold entry
  split
  next infeasible =>
    have empty : ws = [] := by simpa [PacketTrace,infeasible] using run
    simp [empty]
  next =>
    rw [source_exact q _ _ char]
    dsimp only
    split
    next zero => simp [zero]
    next =>
      rw [table_exact q _ _ _ char ht legal]
      simp [SourceEntryExpr.finish,cell,List.getD_eq_getElem?_getD]

end ModeCount.PacketPreparation
