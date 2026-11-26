import ModeCount.SparseGroupedNetwork
import ModeCount.GroupedExpressions
import ModeCount.SparseArrayScan
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Order.Lex
import Mathlib.Data.Finset.Sort

namespace ModeCount.SparseBranchProgram
open Finset SparseQueryValue SparseGroupedCount SparseGroupedWords SparseGroupedNetwork CNFOrdered
open scoped Classical
noncomputable section

variable {I V G H : Type} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
  [Fintype G] [LinearOrder G] [Fintype H] [LinearOrder H]
variable (ms : I → Finset (Finset V)) (rg : I → G) (cg : V → H)

def size (b : G×H) := Fintype.card (Block ms rg cg b)

/-- _incidences sorts by equation first and then by variable. -/
def orderedBlock (b : G×H) : Fin (size ms rg cg b) ≃ Block ms rg cg b := by
  let key := fun x : Block ms rg cg b => toLex (x.val.1,x.val.2.val)
  have inj : Function.Injective key := by
    rintro ⟨⟨i,v⟩,hx⟩ ⟨⟨j,w⟩,hy⟩ e
    have pair : (i,v.val)=(j,w.val) := toLex_inj.mp e
    obtain rfl : i=j := congrArg Prod.fst pair
    obtain rfl : v=w := Subtype.ext (congrArg Prod.snd pair)
    rfl
  letI := LinearOrder.lift' key inj
  exact (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

/-- IDs are issued by nested loops over row group, column group, bit. -/
def wireNumbers (d : Degrees (size ms rg cg)) :
    Fin (Fintype.card (Wire d)) ≃ Wire d := by
  let key := fun x : Wire d => toLex (x.1.1,toLex (x.1.2,x.2.val))
  have inj : Function.Injective key := by
    rintro ⟨⟨g,h⟩,i⟩ ⟨⟨g',h'⟩,j⟩ eq
    have pair := toLex_inj.mp eq
    have first := congrArg Prod.fst pair
    have rest := toLex_inj.mp (congrArg Prod.snd pair)
    simp only at first rest
    obtain rfl := first
    obtain rfl : h=h' := congrArg Prod.fst rest
    obtain rfl : i=j := Fin.ext (congrArg Prod.snd rest)
    rfl
  letI := LinearOrder.lift' key inj
  exact (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

def ordering (T : Type) [Fintype T] [LinearOrder T] : Order T :=
  (Order.range _).map (Fintype.orderIsoFinOfCardEq T rfl).toEquiv

def maxDegree : ℕ := univ.sup (fun i => (ms i).sup Finset.card)

private theorem within (i : I) (w : Finset V) (member : w∈ms i) : w.card ≤ maxDegree ms :=
  (Finset.le_sup (f:=Finset.card) member).trans (Finset.le_sup (f:=fun i => (ms i).sup Finset.card) (mem_univ i))

def scale (m n s : ℕ) := max 1 ((max m (n+1)) ⌈/⌉ s)

private theorem capacity (m n s : ℕ) (hs : 2 ≤ s) : m ≤ scale m n s*s := by
  have budget := le_smul_ceilDiv (a:=s) (b:=max m (n+1)) (by omega : 0 < s)
  have : m ≤ s*((max m (n+1)) ⌈/⌉ s) := (le_max_left ..).trans budget
  unfold scale
  rw [mul_comm]
  exact this.trans (Nat.mul_le_mul_left _ (le_max_right ..))

private def blocks : Fin (Fintype.card (G×H)) ≃ G×H := by
  letI : LinearOrder (G×H) := LinearOrder.lift' (toLex : G×H → Lex (G×H)) toLex.injective
  exact (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

def orderedSum {B A : Type} [Fintype B] [DecidableEq B] [AddCommMonoid A] {r : ℕ} (dim : B → ℕ)
    (flat : Fin r ≃ B) (term : Degrees dim → A) :=
  let back := Equiv.piCongrLeft (fun b => Fin (dim b+1)) flat
  SparseArrayScan.scanSum (dim ∘ flat) (fun digits => term (back digits))

theorem ordered_sum {B A : Type} [Fintype B] [DecidableEq B] [AddCommMonoid A] {r : ℕ} (dim : B → ℕ)
    (flat : Fin r ≃ B) (term : Degrees dim → A) : orderedSum dim flat term=∑ d, term d := by
  let back := Equiv.piCongrLeft (fun b => Fin (dim b+1)) flat
  change SparseArrayScan.scanSum _ (fun digits => term (back digits))=_
  rw [SparseArrayScan.scan_sum]
  exact back.sum_comp term

def run (n s : ℕ) (hs : 2 ≤ s) (strong : Bool) :=
  let k := maxDegree ms
  let cutoff := GroupedSource.cap k (Fintype.card I) (GroupedSource.precision n)
  let term := fun d : Degrees (size ms rg cg) =>
    let m := Fintype.card (Wire d)
    recursiveArray ms rg cg (orderedBlock ms rg cg) n d (wireNumbers ms rg cg d)
      (ordering G) (ordering H) s (scale m n s) hs (capacity m n s hs) strong
  let flat := blocks (G:=G) (H:=H)
  (storedRead n (orderedSum (size ms rg cg) flat fun d =>
    if GroupedSource.accepts (∑ b,(d b).val) cutoff then term d else 0)).val

/-- The grouped branch invokes the ordered recursive solver on each
indexed network. Its precision may exceed the number of free variables. -/
theorem exact_count (n s : ℕ) (hs : 2 ≤ s) (enough : Fintype.card V≤n) (strong : Bool) :
    run ms rg cg n s hs strong=(models ms).card := by
  classical
  simp only [run,ordered_sum,GroupedSource.cap,GroupedSource.precision,GroupedSource.accepts,Nat.add_sub_cancel,
    recursive_array_correct]
  exact grouped_count ms rg cg (orderedBlock ms rg cg) (maxDegree ms) n enough (within ms)

end
end ModeCount.SparseBranchProgram
