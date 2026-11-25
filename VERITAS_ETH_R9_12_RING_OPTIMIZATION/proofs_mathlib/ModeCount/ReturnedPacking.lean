import ModeCount.PackingRun
import ModeCount.PythonInventory
import ModeCount.OccurrencePacking
import ModeCount.ChildDecrease
namespace ModeCount.WholeWord
open Finset
open scoped Classical

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

/-- Rounding the actual maximum of the returned histogram to a packet width
preserves the 3M bound. The input variance belongs to this labeling. -/
theorem rounded_capacity {m Δ L : ℕ} (loads : K × K → ℕ) (width : 0<L)
    (large : 2*(Fintype.card K^2)^2*Δ ≤ m) (room : L*(Fintype.card K)^2 ≤ m)
    (var : (∑ c, ((loads c:ℝ)-(m:ℝ)/(Fintype.card K:ℝ)^2)^2)≤2*m*Δ) :
    let H := ((univ.sup loads+L-1)/L)*L
    (∀ c,loads c≤H) ∧ L∣H ∧ H*(Fintype.card K)^2≤3*m := by
  let D := (Fintype.card K)^2
  have pos : (0:ℝ)<D := by exact_mod_cast pow_pos Fintype.card_pos 2
  change (∑ c, ((loads c:ℝ)-(m:ℝ)/(Fintype.card K:ℝ)^2)^2)≤_ at var
  have castD : (D:ℝ)=(Fintype.card K:ℝ)^2 := by simp [D]
  rw [←castD] at var
  obtain ⟨c,_,maxeq⟩ := exists_mem_eq_sup univ univ_nonempty loads
  have t := (single_le_sum (f:=fun γ => ((loads γ:ℝ)-m/(D:ℝ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ c)).trans var
  have scaled : ((loads c:ℝ)*D-m)^2 ≤ 2*m*Δ*(D:ℝ)^2 := by
    calc _ = ((loads c:ℝ)-m/D)^2*(D:ℝ)^2 := by field_simp <;> ring
         _ ≤ _ := mul_le_mul_of_nonneg_right t (sq_nonneg _)
  have lim : 2*(D:ℝ)^2*Δ ≤ m := by exact_mod_cast large
  have upper : (2:ℝ)*m*Δ*(D:ℝ)^2≤(m:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg m)]
  have Hmax : univ.sup loads*D≤2*m := by
    rw [maxeq]
    have absBound := (abs_le_of_sq_le_sq' (scaled.trans upper) (Nat.cast_nonneg m)).2
    exact_mod_cast (show (loads c:ℝ)*D≤2*m by linarith)
  let x := univ.sup loads
  let blocks := (x+L-1)/L
  have div := Nat.div_add_mod (x+L-1) L
  have rem := Nat.mod_lt (x+L-1) width
  have cap : x≤blocks*L ∧ blocks*L≤x+L := by dsimp [blocks]; rw [Nat.mul_comm L] at div; omega
  refine ⟨fun c => (le_sup (mem_univ c)).trans cap.1, dvd_mul_left _ _,?_⟩
  change blocks*L*D ≤ 3*m
  have h := Nat.mul_le_mul_right D cap.2
  rw [Nat.add_mul] at h
  change x*D≤2*m at Hmax
  change L*D ≤ m at room
  omega


/-- The word traversal and the canonical padded inventory yield the manuscript
child-size bound. No balancing labeling, inventory, or child decrease is supplied. -/
theorem returned_children {m Δ a : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (edges : Fin m → Edge R C)
    (vs : List (R⊕C)) (nd : vs.Nodup) (complete : ∀ v,v∈vs)
    (rows : ∀ x,(univ.filter fun i => (edges i).1=x).card≤Δ)
    (cols : ∀ y,(univ.filter fun i => (edges i).2=y).card≤Δ)
    (large : 2*((64^a)^2)^2*Δ ≤ m) (room : 2^a*(64^a)^2 ≤ m) (active : 0 < m) :
    let done := vs.foldl (assign edges (words 64 a)) (fun _ => none)
    let f := fun x => read done (.inl x)
    let g := fun y => read done (.inr y)
    let loads := load (graph edges) univ f g
    let h := (univ.sup loads+2^a-1)/2^a
    let H := h*2^a
    let P := ∑ p : PythonInventory.Pattern 64 a, PythonInventory.blocks H p
    (∀ γ, loads γ≤H) ∧ P*2^a=H*(64^a)^2 ∧ P*2^a≤3*m ∧
      ∀ (i : Fin a) (b : Fin 64),
        let label := Sum.elim (fun e => f (edges e).1 i) (fun e => g (edges e).2 i)
        let child := Fintype.card {e : Fin m ⊕ Fin m // label e=b}
        32*child≤3*m ∧ child < m := by
  dsimp only
  let done := vs.foldl (assign edges (words 64 a)) (fun _ => none)
  let f := fun x => read done (.inl x)
  let g := fun y => read done (.inr y)
  let loads := load (graph edges) univ f g
  let h := (univ.sup loads+2^a-1)/2^a
  let H := h*2^a
  let P := ∑ p : PythonInventory.Pattern 64 a, PythonInventory.blocks H p
  have v := (packing_variance edges (words 64 a) (covers 64 a) vs nd complete Δ rows cols).2
  have cap := rounded_capacity (m:=m) (Δ:=Δ) (L:=2^a) loads (by positivity)
    (by simpa using large) (by simpa using room) v
  have inv : P*2^a=H*(64^a)^2 := PythonInventory.inventory 64 a h
  have bound : P*2^a≤3*m := by rw [inv]; simpa using cap.2.2
  refine ⟨cap.1,inv,bound,?_⟩
  intro i b
  have shrink := Packet.child_decreases (packets:=P) (width:=2^a) (graph edges) f g cap.1
    (by simpa using inv) (by simpa using bound) (by simpa using active) i b
  dsimp only at shrink
  simp only [Fintype.card_fin] at shrink
  constructor
  · refine le_trans (Nat.mul_le_mul_left 32 (le_of_eq ?_)) shrink.1
    apply @Fintype.card_congr'
    rfl
  · refine lt_of_le_of_lt (le_of_eq ?_) shrink.2
    apply @Fintype.card_congr'
    rfl

end ModeCount.WholeWord
