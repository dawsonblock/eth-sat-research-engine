import ModeCount.DirectedSample

namespace ModeCount.DirectedLayout.Layout
open RawLayout Packet Finset
open scoped Classical

/-- Scalar accumulators in point_contraction, ordered by the tuple generator
and then by ascending group number. The argument supplies the child value. -/
def accumulate {A : Type*} [CommSemiring A] {n groups : ℕ} (child : Fin n → Fin groups → A) : A :=
  (List.finRange n).foldl (fun total pos =>
    total + (List.finRange groups).foldl (fun term g => term * child pos g) 1) 0

theorem accumulate_eq {A : Type*} [CommSemiring A] {n groups : ℕ} (child : Fin n → Fin groups → A) :
    accumulate child = ∑ pos, ∏ g, child pos g := by
  have inv (m : ℕ) : (List.finRange m).toFinset=univ := by ext; simp
  have inner (pos : Fin n) : (List.finRange groups).foldl (fun acc g => acc*child pos g) 1 =
      ∏ g, child pos g := by
    rw [← inv groups,List.prod_toFinset _ (List.nodup_finRange _),List.prod_eq_foldl,List.foldl_map]
  unfold accumulate
  simp_rw [inner]
  rw [← inv n,List.sum_toFinset _ (List.nodup_finRange _),List.sum_eq_foldl,List.foldl_map]

variable {E A : Type*} {q groups : ℕ} [Fintype E] [DecidableEq E] [CommRing A]
    (d : Layout E (Fin q) (Fin groups)) {V : Fin groups → Type*} [∀ g, Fintype (V g)]
    (vertex : ∀ g, {e // label d.row d.col e = g} → V g)
    (entry : ∀ g v, ({e // vertex g e=v} → Bool) → A)

/-- Exact point evaluation by the source traversal's two nested accumulators. -/
theorem ordered_point {a : ℕ} (hi : d.i<a) (within : ∀ e,d.slot e<2^a) (j : ℤ)
    (p w : ℕ) (hw : 0<w) (bound : w≤a+1-d.i) (nilpotent : (2:A)^p=0) (z invOdd : A) :
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    let t := 2^d.i*(2*j+1)
    accumulate (fun pos g => (d.paddedChild vertex entry S (a+1) p w t z invOdd
      ((d.positions p w hw).symm pos).val g).contract) =
    rawPoint d.row d.col d.packet d.slot (oldProduct (label d.row d.col) vertex entry) S (a+1) t z invOdd := by
  dsimp only
  rw [accumulate_eq]
  exact (d.stream_contraction vertex entry hi within j p w hw bound nilpotent z invOdd).symm

private theorem crossing_orientation (r c : E) (same : d.packet r=d.packet c)
    (cross : d.row r ≠ d.col c) :
    d.slot r/2^d.i%2=d.slot c/2^d.i%2 := by
  have br : d.orientation (d.slot r)=d.orientation (d.slot c) := by
    by_contra diff
    have opp : d.orientation (d.slot r)=(!(d.orientation (d.slot c))) := by
      generalize d.orientation (d.slot r)=x at diff ⊢
      generalize d.orientation (d.slot c)=y at diff ⊢
      cases x <;> cases y <;> simp_all
    exact cross (by simp [row,col,same,opp])
  simp only [orientation,decide_eq_decide] at br
  omega

/-- Direct connection with the sampling primitive of the all-depth theorem.
The two domains may have different cardinality. Their constructed child
sums are equal by the independently derived contractions of the raw parent. -/
theorem ordered_refines_network_sample {a : ℕ} (hi : d.i<a) (within : ∀ e,d.slot e<2^a) (j : ℤ)
    (p w : ℕ) (hw : 0<w) (bound : w≤a+1-d.i) (nilpotent : (2:A)^p=0) (z invOdd : A) :
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    let t := 2^d.i*(2*j+1)
    accumulate (fun pos g => (d.paddedChild vertex entry S (a+1) p w t z invOdd
      ((d.positions p w hw).symm pos).val g).contract) =
    networkSample d.row d.col d.packet d.slot d.i vertex entry S (a+1) p w t z invOdd := by
  dsimp only
  refine (d.ordered_point vertex entry hi within j p w hw bound nilpotent z invOdd).trans ?_
  exact network_sample_exact d.row d.col d.packet d.slot d.i vertex entry _ _ _ _ _ _ _
    nilpotent (by omega) bound (RawLayout.geometry d.row d.col d.packet d.slot d.i hi within
      d.crossing_orientation j)

end ModeCount.DirectedLayout.Layout
