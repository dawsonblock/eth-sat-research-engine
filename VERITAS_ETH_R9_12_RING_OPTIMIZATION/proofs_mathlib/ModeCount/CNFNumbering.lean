import ModeCount.CNFOrderedLayout
import ModeCount.CNFPositions

namespace ModeCount.CNFOrdered
open CNFChain
open scoped Classical
noncomputable section

def Order.range (d : ℕ) : Order (Fin d) := ⟨List.finRange d,List.nodup_finRange d,List.mem_finRange⟩

def Order.map {A B : Type} (o : Order A) (e : A ≃ B) : Order B :=
  ⟨o.values.map e,o.unique.map e.injective,fun b => List.mem_map.mpr ⟨e.symm b,o.all _,e.apply_symm_apply _⟩⟩

def Order.sum {A B : Type} (l : Order A) (r : Order B) : Order (A ⊕ B) :=
  ⟨l.values.map Sum.inl ++ r.values.map Sum.inr,
   List.nodup_append.mpr ⟨l.unique.map Sum.inl_injective,r.unique.map Sum.inr_injective,by simp [List.disjoint_left]⟩,
   fun v => by cases v <;> simp [l.all,r.all]⟩

/-- Variables or clauses in ascending ordinal order, then local port index. -/
def Ordinals {n : ℕ} (d : Fin n → ℕ) : Order ((v : Fin n) × Fin (d v)) where
  values := (List.finRange n).flatMap fun v => (List.finRange (d v)).map (Sigma.mk v)
  unique := List.nodup_flatMap.mpr ⟨fun v _ => (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl),
    (List.nodup_finRange _).imp (fun ne e l r => by
      obtain ⟨i,_,eq₁⟩ := List.mem_map.mp l
      obtain ⟨j,_,eq₂⟩ := List.mem_map.mp r
      exact ne (congrArg Sigma.fst (eq₁.trans eq₂.symm)))⟩
  all e := List.mem_flatMap.mpr ⟨e.1,List.mem_finRange _,List.mem_map.mpr ⟨e.2,List.mem_finRange _,rfl⟩⟩

def Order.number {A : Type} (o : Order A) : Fin o.values.length ≃ A :=
  Equiv.ofBijective o.values.get ⟨fun _ _ => o.unique.get_inj_iff.mp,fun a => List.mem_iff_get.mp (o.all a)⟩

variable {n : ℕ} (rows : List (List ℤ)) (ok : DIMACSBody.valid n rows)

def rowOrder := (Order.range rows.length).sum
  (Ordinals fun v => nodes (@CNFPositions.uses rows n v))

/-- Internal links are emitted before external clause occurrences. The latter
use clause-major order, independently of the dictionary of used variables. -/
def segmentOrder : Order (Segment (@CNFPositions.uses rows n)) :=
  let bridges := Ordinals fun v => nodes (@CNFPositions.uses rows n v)-1
  let literals := (Ordinals (fun r : Fin rows.length => (rows.get r).length)).map
    (CNFPositions.occurrenceEquiv rows ok).symm
  (bridges.sum literals).map (Equiv.sumComm _ _)

/-- Port numbers 2*j and 2*j+1 are the left and right halves of segment j. -/
def halvesOrder {A : Type} (o : Order A) : Order (A × Bool) where
  values := o.values.flatMap fun e => [(e,false),(e,true)]
  unique := List.nodup_flatMap.mpr ⟨by simp, o.unique.imp (fun ne p l r => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l r
    rcases l with rfl|rfl <;> rcases r with h|h <;> exact ne (congrArg Prod.fst h))⟩
  all := by rintro ⟨e,b⟩; apply List.mem_flatMap.mpr; exact ⟨e,o.all _,by cases b <;> simp⟩

def width (rows : List (List ℤ)) := Finset.univ.sup (fun r : Fin rows.length => (rows.get r).length)
def size (n : ℕ) (rows : List (List ℤ)) := max 2 (n+rows.length)
def sizeConstant (rows : List (List ℤ)) := max 2 (4*width rows)

theorem wire_room :
    (halvesOrder (segmentOrder rows ok)).values.length ≤ sizeConstant rows * size n rows := by
  let ord := halvesOrder (segmentOrder rows ok)
  have len : ord.values.length=Fintype.card (Wire (@CNFPositions.uses rows n)) := by
    simpa using Fintype.card_congr ord.number
  rw [show (halvesOrder (segmentOrder rows ok)).values.length=ord.values.length from rfl,len]
  exact (CNFPositions.wire_bound rows ok (width rows) (fun r => Finset.le_sup (s:=Finset.univ)
    (f:=fun i : Fin rows.length => (rows.get i).length) (Finset.mem_univ r))).trans
    (Nat.mul_le_mul (Nat.le_max_right ..) ((Nat.le_add_left ..).trans (Nat.le_max_right ..)))

end
end ModeCount.CNFOrdered
