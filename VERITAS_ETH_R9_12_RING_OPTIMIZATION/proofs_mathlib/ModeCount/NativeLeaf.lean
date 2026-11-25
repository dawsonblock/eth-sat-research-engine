import ModeCount.NativeWorking
import ModeCount.LeafLoop
import ModeCount.ChildLift

namespace ModeCount.NativeJet
open Polynomial NativeProduct Creation Packet
open scoped Polynomial

def jetAdd (p : ℕ) (a b : Array2) : Array2 := fun v u => wideMask p (a v u + b v u)
def jetOne : Array2 := fun v u => if v=0 ∧ u=0 then 1 else 0

private theorem read_add_array (p e count ell : ℕ) (tap : ℕ → ℕ) (a b : Array2) :
    readJet p e count ell tap (jetAdd p a b) =
      readJet p e count ell tap a + readJet p e count ell tap b := by
  simp only [readJet, jetAdd, value, scalar, RingHom.comp_apply, wide_mask, map_add, add_mul,
    Finset.sum_add_distrib]

private theorem read_unit (p e count ell : ℕ) (tap : ℕ → ℕ) (he : 0<e) (hell : 0<ell) :
    readJet p e count ell tap jetOne = 1 := by
  classical
  have c (v : ℕ) : scalar p e count tap (jetOne v) = if v=0 then 1 else 0 := by
    by_cases hv : v=0
    · simp [hv, scalar, value, jetOne, apply_ite, ite_mul, he]
    · simp [hv, scalar, value, jetOne]
  simp [readJet, value, c, apply_ite, ite_mul, hell]

/-- Use an integer coefficient array at every vertex product and assignment sum. -/
def foldEntries {R : Type*} (op : R → R → R) (base : R) : (n : ℕ) → (Fin n → R) → R
  | 0,_ => base
  | n+1,f => op (foldEntries op base n (fun i => f i.castSucc)) (f (Fin.last n))


private theorem fold_sum {B R : Type*} [CommSemiring R] (d : B → R) (op : B → B → B)
    (base : B) (hz : d base = 0) (h : ∀ x y, d (op x y) = d x + d y) (n : ℕ) (v : Fin n → B) :
    d (foldEntries op base n v) = LeafLoop.assignmentLoop n (fun i => d (v i)) := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [foldEntries, LeafLoop.assignmentLoop, h, ih]

private theorem fold_prod {B R : Type*} [CommSemiring R] (d : B → R) (op : B → B → B)
    (base : B) (ho : d base = 1) (h : ∀ x y, d (op x y) = d x * d y) (n : ℕ) (v : Fin n → B) :
    d (foldEntries op base n v) = LeafLoop.vertexLoop n (fun i => d (v i)) := by
  induction n with
  | zero => exact ho
  | succ n ih => rw [foldEntries, LeafLoop.vertexLoop, h, ih]

variable {E V Q : Type*} [Fintype E] [Fintype V] [Fintype Q]
variable (H : ChildNetwork E V Q Array2) (wire : E ≃ Fin (Fintype.card E))
variable (vertex : Fin (Fintype.card (V ⊕ Q)) ≃ (V ⊕ Q))

def direct (p f e ell : ℕ) : Array2 :=
  foldEntries (jetAdd p) (fun _ _ => 0) (2^Fintype.card E) fun word =>
    foldEntries (product p e (taps f e).length ell (index f e)) jetOne
      (Fintype.card (V ⊕ Q)) fun i =>
        LeafLoop.entry H (fun edge => word.val.testBit (wire edge).val) (vertex i)

private theorem map_direct {A : Type*} [CommSemiring A] [DecidableEq E]
    (p f e ell : ℕ) (d : Array2 → A)
    (zero : d (fun _ _ => 0) = 0) (one : d jetOne = 1)
    (add : ∀ x y, d (jetAdd p x y) = d x + d y)
    (mul : ∀ x y, d (product p e (taps f e).length ell (index f e) x y) = d x * d y) :
    d (direct H wire vertex p f e ell) = (mapNetwork H d).contract := by
  have entry (bits : E → Bool) (v : V ⊕ Q) :
      d (LeafLoop.entry H bits v) = LeafLoop.entry (mapNetwork H d) bits v := by
    cases v <;> rfl
  calc
    _ = LeafLoop.run (mapNetwork H d) wire vertex := by
      unfold direct LeafLoop.run
      rw [fold_sum d _ _ zero add]
      congr 1
      funext word
      rw [fold_prod d _ _ one mul]
      exact congrArg (LeafLoop.vertexLoop _) (funext fun i => entry _ _)
    _ = _ := LeafLoop.run_eq _ _ _

/-- A ring hom transports the two-variable numerical result, including into
the working ring used for recursive recovery via NativeJet.transport. -/
theorem native_leaf [DecidableEq E] (p f e ell : ℕ) (he : 0<e) (hell : 0<ell)
    {A : Type*} [CommRing A]
    (proj : Creation.RingUV (defining p e (taps f e).length (index f e)) ell →+* A) :
    let read := readJet p e (taps f e).length ell (index f e)
    proj (read (direct H wire vertex p f e ell)) =
      (mapNetwork H (proj ∘ read)).contract := by
  dsimp only
  let rd := readJet p e (taps f e).length ell (index f e)
  apply map_direct H wire vertex p f e ell (proj ∘ rd)
  · have h : rd (fun _ _ => 0) = 0 := by simp [rd, readJet, scalar, value]
    exact (congrArg proj h).trans proj.map_zero
  · exact (congrArg proj (read_unit p e _ ell _ he hell)).trans proj.map_one
  · intro x y
    exact (congrArg proj (read_add_array p e _ ell _ x y)).trans (proj.map_add _ _)
  · intro x y
    exact (congrArg proj (jet_product p e _ ell _ he (fun j hj => by
      have hm := List.getElem_mem (l := taps f e) (n := j) hj
      simpa [index, List.getElem?_eq_getElem hj] using List.mem_range.mp (List.mem_filter.mp hm).1) x y)).trans (proj.map_mul _ _)

end ModeCount.NativeJet
