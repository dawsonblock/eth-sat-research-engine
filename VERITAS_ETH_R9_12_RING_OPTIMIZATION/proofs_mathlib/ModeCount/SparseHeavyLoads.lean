import ModeCount.SparseHeavyBranches

namespace ModeCount.SparseHeavyLoads
open Finset SparseQueryValue SparseHeavyBranches
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}
def frequency (ms : I → Finset (Finset (Fin n))) (v : Fin n) :=
  (univ.filter fun i => v∈scope (ms i)).card

def threshold (ms : I → Finset (Finset (Fin n))) :=
  let lam := max 1 (n-1).size
  let root := Nat.sqrt lam
  let total := ∑ i,(scope (ms i)).card
  max 1 ((total+n-1)/n)*(if root*root=lam then root else root+1)

def heavy (ms : I → Finset (Finset (Fin n))) (v : Fin n) := threshold ms < frequency ms v

abbrev H (ms : I → Finset (Finset (Fin n))) := {v // heavy ms v}
abbrev F (ms : I → Finset (Finset (Fin n))) := {v // ¬heavy ms v}

def tagged (ms : I → Finset (Finset (Fin n))) (i : I) : Finset (Finset (H ms ⊕ F ms)) :=
  (ms i).image fun m => m.map (Equiv.sumCompl (heavy ms)).symm.toEmbedding

def restricted (ms : I → Finset (Finset (Fin n))) (h : Finset (H ms)) (i : I) :=
  restrictRow (tagged ms i) h

def branchRows (ms : I → Finset (Finset (Fin n))) (h : Finset (H ms))
    (i : live (restricted ms h)) := restricted ms h i.val

private theorem witness {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]
    (ms : Finset (Finset (X⊕Y))) (h : Finset X) (w : Finset Y) (hw : w∈restrictRow ms h) :
    ∃ m∈ms,m.toRight=w := by
  let fiber := ms.filter fun m => m.toLeft⊆h ∧ m.toRight=w
  have odd : (fiber.card : ZMod 2)=1 := (mem_filter.mp hw).2
  have ne : fiber≠∅ := by intro e; simp [e] at odd
  obtain ⟨m,hm⟩ := nonempty_iff_ne_empty.mpr ne
  exact ⟨m,(mem_filter.mp hm).1,(mem_filter.mp hm).2.2⟩

theorem scope_subset (ms : I → Finset (Finset (Fin n))) (h : Finset (H ms))
    (i : I) (v : F ms) (hv : v∈scope (restricted ms h i)) : v.val∈scope (ms i) := by
  obtain ⟨w,member,hit⟩ := mem_biUnion.mp hv
  obtain ⟨t,ht,right⟩ := witness (tagged ms i) h w member
  obtain ⟨orig,inside,rfl⟩ := mem_image.mp ht
  have mem : Sum.inr v ∈ orig.map (Equiv.sumCompl (heavy ms)).symm.toEmbedding := by
    apply mem_toRight.mp
    rwa [right]
  obtain ⟨x,hx,eq⟩ := mem_map.mp mem
  have equal := congrArg (Equiv.sumCompl (heavy ms)) eq
  have key : x=v.val := by simpa using equal
  exact mem_biUnion.mpr ⟨orig,inside,key ▸ hx⟩

theorem threshold_le (ms : I → Finset (Finset (Fin n))) (hn : 0<n)
    (R : ℕ) (cnt : Fintype.card I≤6*n) (rows : ∀ i,(scope (ms i)).card≤R) :
    threshold ms≤(6*R+1)*(n.size+1) := by
  let total := ∑ i,(scope (ms i)).card
  have sum : total≤(6*R)*n := calc
    total ≤ Fintype.card I*R := by simpa [total] using sum_le_sum (s:=univ) (fun i _ => rows i)
    _ ≤ (6*n)*R := Nat.mul_le_mul_right R cnt
    _ = _ := by ring
  have avg : (total+n-1)/n<6*R+1 := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.add_mul,Nat.one_mul]; omega)
  have le := Nat.size_le_size (Nat.sub_le n 1)
  have nz : 0<n.size := by by_contra! bad; have := Nat.size_le.mp bad; simp at this; omega
  have lam : max 1 (n-1).size ≤ n.size := max_le nz le
  have sq := (Nat.sqrt_le_self _).trans lam
  unfold threshold
  apply Nat.mul_le_mul
  · change max 1 ((total+n-1)/n)≤_
    exact max_le (by omega) (by omega)
  · split <;> omega

theorem branch_bounds (ms : I → Finset (Finset (Fin n))) (h : Finset (H ms))
    (R : ℕ) (hn : 0<n) (cnt : Fintype.card I≤6*n) (rows : ∀ i,(scope (ms i)).card≤R) :
    Fintype.card (live (restricted ms h))≤6*n ∧ Fintype.card (F ms)≤6*n ∧
    (∀ i,(scope (branchRows ms h i)).card≤(6*R+1)*(n.size+1)) ∧
    (∀ v : F ms,(univ.filter fun i => v∈scope (branchRows ms h i)).card≤(6*R+1)*(n.size+1)) := by
  refine ⟨(Fintype.card_subtype_le _).trans cnt,?_,?_,?_⟩
  · have le := Fintype.card_subtype_le (fun v : Fin n => ¬heavy ms v)
    simp only [Fintype.card_fin] at le
    exact le.trans (by omega)
  · intro i
    have inc : (scope (branchRows ms h i)).card≤(scope (ms i.val)).card :=
      card_le_card_of_injOn Subtype.val (fun v hv => scope_subset ms h i.val v hv) Subtype.val_injective.injOn
    have lim : R≤(6*R+1)*(n.size+1) := calc
      R ≤ 6*R+1 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    exact inc.trans ((rows _).trans lim)
  · intro v
    have inc : (univ.filter fun i => v∈scope (branchRows ms h i)).card≤frequency ms v.val :=
      card_le_card_of_injOn Subtype.val (fun i hi => mem_filter.mpr ⟨mem_univ _,
        scope_subset ms h i.val v (mem_filter.mp hi).2⟩) Subtype.val_injective.injOn
    exact inc.trans ((Nat.le_of_not_gt v.property).trans (threshold_le ms hn R cnt rows))

end
end ModeCount.SparseHeavyLoads
