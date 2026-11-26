import ModeCount.SparseHeavyBranches
import ModeCount.PackingSchedule
import Mathlib.Data.Nat.Choose.Bounds

namespace ModeCount.SparseDegreeAdmission
open Finset SparseSourceGroups SparseQueryValue CNFOrdered
open scoped Classical
noncomputable section

private def layout (T : Type) [Fintype T] [LinearOrder T] (n : ℕ) :
    T ≃ ((g : Fin (parts n)) × Fin (blockSize (Fintype.card T) (parts n) g)) := by
  let d := blockSize (Fintype.card T) (parts n)
  let o := Ordinals d
  have len : o.values.length = Fintype.card T := by
    have eq := Fintype.card_congr o.number
    simp only [Fintype.card_fin,Fintype.card_sigma] at eq
    rw [eq]
    simp only [d,blockSize,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole,
      Fin.card_filter_val_lt,min_eq_right (Nat.mod_lt _ (first_parts n).1).le]
    simpa [Nat.cast_id,add_comm] using Nat.mod_add_div (Fintype.card T) (parts n)
  exact (Fintype.orderIsoFinOfCardEq T rfl).symm.toEquiv.trans ((finCongr len.symm).trans o.number)

def bucket (T : Type) [Fintype T] [LinearOrder T] (n : ℕ) (g : Fin (parts n)) :=
  (univ : Finset T).filter fun x => group T n x=g

theorem bucket_card (T : Type) [Fintype T] [LinearOrder T] (n : ℕ) (g : Fin (parts n)) :
    (bucket T n g).card=blockSize (Fintype.card T) (parts n) g := by
  let f := layout T n
  have key (x : T) : (f x).1=group T n x := rfl
  let e : ↥(bucket T n g) ≃ Fin (blockSize (Fintype.card T) (parts n) g) :=
    { toFun := fun x => Fin.cast (congrArg _ ((key x.val).trans (mem_filter.mp x.property).2)) (f x.val).2
      invFun := fun i => ⟨f.symm ⟨g,i⟩,mem_filter.mpr ⟨mem_univ _,by rw [←key]; simp⟩⟩
      left_inv := by
        intro x; apply Subtype.ext
        apply f.injective
        simp only [Equiv.apply_symm_apply]
        have h := (key x.val).trans (mem_filter.mp x.property).2
        apply Sigma.ext h.symm
        exact (Fin.heq_ext_iff (congrArg _ h.symm)).mpr rfl
      right_inv := by intro i; apply Fin.ext; exact congrArg (fun p => p.2.val) (f.apply_symm_apply ⟨g,i⟩) }
  simpa using Fintype.card_congr e

theorem scaled_bucket (T : Type) [Fintype T] [LinearOrder T] (n : ℕ) (g : Fin (parts n)) :
    (bucket T n g).card*parts n ≤ Fintype.card T+parts n := by
  rw [bucket_card,blockSize]
  have := Nat.div_mul_le_self (Fintype.card T) (parts n)
  split <;> simp_all [Nat.add_mul] <;> omega

variable {I V : Type} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]

/-- Sizes of the same incidence rectangles used by the degree preflight. -/
def cells (ms : I → Finset (Finset V)) (n : ℕ) (g h : Fin (parts n)) :=
  ∑ i∈bucket I n g, ((scope (ms i)).filter fun v => group V n v=h).card

theorem cells_size (ms : I → Finset (Finset V)) (n : ℕ) (g h : Fin (parts n)) :
    cells ms n g h=SparseBranchProgram.size ms (group I n) (group V n) (g,h) := by
  let A := bucket I n g
  let vals := fun i : I => (scope (ms i)).filter fun v => group V n v=h
  let e : ((i : ↥A) × ↥(vals i.val)) ≃ SparseGroupedCount.Block ms (group I n) (group V n) (g,h) :=
    { toFun := fun ⟨i,v⟩ => ⟨⟨i.val,v.val,(mem_filter.mp v.property).1⟩,
        Prod.ext (mem_filter.mp i.property).2 (mem_filter.mp v.property).2⟩
      invFun := fun ⟨⟨i,v⟩,eq⟩ => ⟨⟨i,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst eq⟩⟩,
        ⟨v.val,mem_filter.mpr ⟨v.property,congrArg Prod.snd eq⟩⟩⟩
      left_inv := by rintro ⟨⟨i,hi⟩,⟨v,hv⟩⟩; rfl
      right_inv := by rintro ⟨⟨i,v⟩,eq⟩; rfl }
  have eq := Fintype.card_congr e
  simp only [Fintype.card_sigma,Fintype.card_coe] at eq
  change (∑ i∈A,(vals i).card)=_
  rw [sum_subtype A (p:=fun i => i∈A) (by simp) (fun i => (vals i).card)]
  exact eq

private theorem one_degree (N d : ℕ) : ResultLoop.wires (N.choose d)≤N := by
  apply Nat.size_le.mpr
  have := Nat.choose_le_two_pow N d
  have := Nat.two_pow_pos N
  omega

private theorem col_cell (ms : I → Finset (Finset V)) (n : ℕ) (g h : Fin (parts n)) :
    cells ms n g h=∑ v∈bucket V n h, ((bucket I n g).filter fun i => v∈scope (ms i)).card := by
  unfold cells
  have part (i : I) : (scope (ms i)).filter (fun v => group V n v=h)=
      (bucket V n h).filter (fun v => v∈scope (ms i)) := by ext; simp [bucket,and_comm]
  simp_rw [part,Finset.card_filter]
  rw [sum_comm]

theorem loads (ms : I → Finset (Finset V)) (n R D : ℕ)
    (rows : ∀ i,(scope (ms i)).card≤R)
    (cols : ∀ v : V,(univ.filter fun i => v∈scope (ms i)).card≤D) :
    (∀ g, ∑ h, cells ms n g h ≤ (bucket I n g).card*R) ∧
    (∀ h, ∑ g, cells ms n g h ≤ (bucket V n h).card*D) := by
  constructor
  · intro g
    unfold cells
    rw [sum_comm]
    have eq (i : I) : ∑ h, ((scope (ms i)).filter fun v => group V n v=h).card=(scope (ms i)).card :=
      (card_eq_sum_card_fiberwise (f:=group V n) (t:=univ) (fun _ _ => mem_univ _)).symm
    simp_rw [eq]
    simpa using sum_le_sum (s:=bucket I n g) (fun i _ => rows i)
  · intro h
    simp_rw [col_cell]; rw [sum_comm]
    have eq (v : V) (g : Fin (parts n)) :
        (bucket I n g).filter (fun i => v∈scope (ms i)) =
        (univ.filter (fun i => v∈scope (ms i))).filter (fun i => group I n i=g) := by
      ext; simp [bucket,and_comm]
    simp_rw [eq]
    have part (v : V) : ∑ g, ((univ.filter fun i => v∈scope (ms i)).filter fun i => group I n i=g).card =
        (univ.filter fun i => v∈scope (ms i)).card :=
      (card_eq_sum_card_fiberwise (f:=group I n) (t:=univ) (fun _ _ => mem_univ _)).symm
    simp_rw [part]
    simpa using sum_le_sum (s:=bucket V n h) (fun v _ => cols v)

/-- Every degree array, even one exceeding the global incidence cap, obeys
the bound. Taking a maximum over the feasible subfamily preserves it. -/
theorem all_arrays (ms : I → Finset (Finset V)) (n R D : ℕ)
    (rows : ∀ i,(scope (ms i)).card≤R)
    (cols : ∀ v : V,(univ.filter fun i => v∈scope (ms i)).card≤D)
    (d : Fin (parts n) → Fin (parts n) → ℕ) :
    let w := fun g h => ResultLoop.wires ((cells ms n g h).choose (d g h))
    (∀ g, ∑ h,w g h ≤ (bucket I n g).card*R) ∧
    (∀ h, ∑ g,w g h ≤ (bucket V n h).card*D) := by
  obtain ⟨r,c⟩ := loads ms n R D rows cols
  exact ⟨fun g => (sum_le_sum fun h _ => one_degree _ _).trans (r g),
    fun h => (sum_le_sum fun g _ => one_degree _ _).trans (c h)⟩

private theorem poly_small (B e : ℕ) : ∃ N,∀ n≥N,(B*(n.size+1)^e)^40≤n := by
  obtain ⟨t,ht⟩ := eventually_poly_le_two_pow ((B*2^e)^40) (e*40)
  refine ⟨2^t,?_⟩
  intro n hn
  have nz := Nat.two_pow_pos t
  have hi : t<n.size := by by_contra! le; have := Nat.size_le.mp le; omega
  let u := n.size-1
  have eq : n.size=u+1 := by dsimp [u]; omega
  have hu : t≤u := by omega
  have lower : 2^u≤n := by
    by_contra! small
    have bad := Nat.size_le.mpr small
    omega
  have grow := Nat.pow_le_pow_left (show n.size+1≤2*(u+1) by omega) e
  calc
    (B*(n.size+1)^e)^40 ≤ (B*(2*(u+1))^e)^40 := Nat.pow_le_pow_left (Nat.mul_le_mul_left B grow) _
    _ = (B*2^e)^40*(u+1)^(e*40) := by simp only [mul_pow,pow_mul]; ring
    _ ≤ 2^u := ht u hu
    _ ≤ n := lower

private theorem eventually_group (C B e : ℕ) : ∃ N,∀ n≥N,∀ s≥n,∀ t≤C*n,
    (t/parts n+1)*(B*(n.size+1)^e) ≤ degreeLimit s := by
  obtain ⟨N,small⟩ := poly_small ((C+1)*B) e
  refine ⟨max N 1,?_⟩
  intro n hn s hs t ht
  have hn' : 1≤n := le_of_max_le_right hn
  let J := parts n
  let D := B*(n.size+1)^e
  let W := (t/J+1)*D
  have jpos : 0<J := (first_parts n).1
  have room : n≤J^4 := (first_parts n).2.1
  have js : J≤n := by
    by_contra! bad
    have l := (first_parts n).2.2 n hn' bad
    exact (Nat.le_self_pow (by decide : 4≠0) n).not_gt l
  have prod : W*J≤((C+1)*D)*n := by
    have le := Nat.div_mul_le_self t J
    dsimp [W]
    calc
      _ = (t/J*J+J)*D := by ring
      _ ≤ (C*n+n)*D := Nat.mul_le_mul_right D (by omega)
      _ = _ := by ring
  have coef : ((C+1)*D)^40≤n := by simpa [D,mul_assoc] using small n (le_of_max_le_left hn)
  have h : W^40*n^10≤n^36*n^10 := calc
    _ ≤ W^40*(J^4)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)
    _ = (W*J)^40 := by ring
    _ ≤ (((C+1)*D)*n)^40 := Nat.pow_le_pow_left prod _
    _ ≤ n*n^40 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ coef
    _ ≤ n^46 := by rw [←pow_succ']; exact Nat.pow_le_pow_right hn' (by decide)
    _ = n^36*n^10 := by ring
  have tail := degreeLimit_spec s
  have bound : W^40≤n^36 := Nat.le_of_mul_le_mul_right h (by positivity : 0<n^10)
  have b : W^40 ≤ (degreeLimit s)^40 := calc
    _ ≤ n^36 := bound
    _ ≤ s^36 := Nat.pow_le_pow_left hs _
    _ = (s^9)^4 := by ring
    _ ≤ ((degreeLimit s)^10)^4 := Nat.pow_le_pow_left tail _
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : (40:ℕ)≠0)).mp b

theorem eventually_admitted (C B e : ℕ) : ∃ N,∀ n≥N,∀ s≥n,
    ∀ (ms : I → Finset (Finset V)), Fintype.card I≤C*n → Fintype.card V≤C*n →
    (∀ i,(scope (ms i)).card≤B*(n.size+1)^e) →
    (∀ v : V,(univ.filter fun i => v∈scope (ms i)).card≤B*(n.size+1)^e) →
    ∀ d : Fin (parts n) → Fin (parts n) → ℕ,
      (∀ g,∑ h, ResultLoop.wires ((cells ms n g h).choose (d g h))≤degreeLimit s) ∧
      (∀ h,∑ g, ResultLoop.wires ((cells ms n g h).choose (d g h))≤degreeLimit s) := by
  obtain ⟨N,ok⟩ := eventually_group C B e
  refine ⟨N,?_⟩
  intro n hn s hs ms hi hv rows cols d
  obtain ⟨r,c⟩ := all_arrays ms n _ _ rows cols d
  have bound (T : Type) [Fintype T] [LinearOrder T] (ht : Fintype.card T≤C*n) (g : Fin (parts n)) :
      (bucket T n g).card*(B*(n.size+1)^e)≤degreeLimit s := by
    rw [bucket_card]
    apply le_trans _ (ok n hn s hs _ ht)
    apply Nat.mul_le_mul_right
    unfold blockSize; split <;> omega
  exact ⟨fun g => (r g).trans (bound I hi g),fun h => (c h).trans (bound V hv h)⟩


/-- Widths obtained from the successive integer binomial divisions in Python. -/
def coefficient (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => coefficient N d*(N-d)/(d+1)

theorem coefficient_eq (N d : ℕ) : coefficient N d=N.choose d := by
  induction d with
  | zero => simp [coefficient]
  | succ d ih => rw [coefficient,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def advance (cap : ℕ) (prev : ℕ → ℕ) (N available : ℕ) :=
  if min (N/2) cap=0 then prev available else
    (range (min (min (N/2) cap) available+1)).sup fun d =>
      prev (available-d)+ResultLoop.wires (coefficient N d)

def maximumDegree (ns : List ℕ) (K : ℕ) :=
  let cap := min K (ns.map (· / 2)).sum
  (ns.foldl (advance cap) (fun _ => 0)) cap

theorem maximum_le (ns : List ℕ) (K : ℕ) : maximumDegree ns K≤ns.sum := by
  have remaining (xs : List ℕ) (cap bound : ℕ) (f : ℕ → ℕ) (ok : ∀ a,f a≤bound) :
      ∀ b,(xs.foldl (advance cap) f) b≤bound+xs.sum := by
    induction xs generalizing bound f with
    | nil => simpa using ok
    | cons N tail ih =>
      simp only [List.foldl_cons,List.sum_cons,←Nat.add_assoc]
      apply ih
      intro a
      unfold advance
      split
      · exact (ok _).trans (Nat.le_add_right ..)
      · apply Finset.sup_le
        intro d _
        rw [coefficient_eq]
        exact Nat.add_le_add (ok _) (one_degree _ _)
  simpa [maximumDegree] using remaining ns (min K (ns.map (· / 2)).sum) 0 (fun _ => 0)
    (fun _ => le_rfl) (min K (ns.map (· / 2)).sum)

/-- Degree preflight computes a maximum over both orientations of the grid. -/
def preflight (ms : I → Finset (Finset V)) (n K : ℕ) :=
  max (univ.sup fun g => maximumDegree (List.ofFn (cells ms n g)) K)
    (univ.sup fun h => maximumDegree (List.ofFn (fun g => cells ms n g h)) K)

theorem uniform_preflight (C B e : ℕ) : ∃ N : ℕ,∀ n≥N,∀ s≥n,
    ∀ (I V : Type) [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]
      (ms : I → Finset (Finset V)), Fintype.card I≤C*n → Fintype.card V≤C*n →
    (∀ i,(scope (ms i)).card≤B*(n.size+1)^e) →
    (∀ v : V,(univ.filter fun i => v∈scope (ms i)).card≤B*(n.size+1)^e) →
    ∀ K, preflight ms n K≤degreeLimit s := by
  obtain ⟨N,ok⟩ := eventually_group C B e
  refine ⟨N,?_⟩
  intro n hn s hs I V _ _ _ _ ms hi hv rows cols K
  obtain ⟨r,c⟩ := loads ms n _ _ rows cols
  have bound (T : Type) [Fintype T] [LinearOrder T] (ht : Fintype.card T≤C*n) (g : Fin (parts n)) :
      (bucket T n g).card*(B*(n.size+1)^e)≤degreeLimit s := by
    rw [bucket_card]; apply le_trans _ (ok n hn s hs _ ht)
    apply Nat.mul_le_mul_right
    unfold blockSize; split <;> omega
  apply max_le <;> apply Finset.sup_le
  · intro g _
    exact (maximum_le _ K).trans (by simpa only [List.sum_ofFn] using (r g).trans (bound I hi g))
  · intro h _
    exact (maximum_le _ K).trans (by simpa only [List.sum_ofFn] using (c h).trans (bound V hv h))

end
end ModeCount.SparseDegreeAdmission
