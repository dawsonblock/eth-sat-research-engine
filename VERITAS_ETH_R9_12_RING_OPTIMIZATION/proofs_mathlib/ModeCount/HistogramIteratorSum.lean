import ModeCount.HistogramIteratorCost
import ModeCount.HistogramWords
import Mathlib.Algebra.MvPolynomial.Coeff

/-! Reindex the actual yield trace by functions from row positions to digits.
The result applies to arbitrary row tables and separately to the all-ones count. -/
namespace ModeCount.Packet.Iterator
open Finset
open scoped Classical

def rowWord {r n : ℕ} (f : Fin r → Fin n) : Word := List.ofFn (fun i => (f i).val)

private theorem rowWord_inj {r n : ℕ} : Function.Injective (@rowWord r n) := by
  intro f g h
  have e := List.ofFn_injective h
  exact funext fun i => Fin.ext (congrFun e i)

private theorem count_rowWord {n : ℕ} (z : Fin n) {r : ℕ} (f : Fin r → Fin n) :
    (rowWord f).count z.val = histogram f z := by
  unfold histogram
  rw [Finset.card_filter]
  induction r with
  | zero => simp [rowWord,List.ofFn_zero]
  | succ r ih =>
    rw [rowWord,List.ofFn_succ,Fin.sum_univ_succ,List.count_cons]
    unfold rowWord at ih
    rw [ih (fun i => f i.succ)]
    by_cases eq : f 0 = z
    · simp [eq,Nat.add_comm]
    · have ne : (f 0).val ≠ z.val := fun h => eq (Fin.ext h)
      simp [eq,ne]

private theorem seed_upper (d : ℕ) (ks : List ℕ) : ∀ a ∈ seed d ks, a < d+ks.length := by
  induction ks generalizing d with
  | nil => simp [seed]
  | cons k ks ih =>
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      simp
    · have b := ih _ _ h
      simp only [List.length_cons]
      omega

private theorem row_upper {r n : ℕ} (f : Fin r → Fin n) : ∀ a ∈ rowWord f, a < n := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact (f i).isLt

def hasCounts (w : Word) {r n : ℕ} (f : Fin r → Fin n) :=
  ∀ z : Fin n, histogram f z = w.count z.val

private theorem hasCounts_iff {w : Word} {r n : ℕ} (bounded : ∀ a ∈ w, a < n) (f : Fin r → Fin n) :
    hasCounts w f ↔ w.Perm (rowWord f) := by
  rw [List.perm_iff_count]
  constructor
  · intro h a
    by_cases ha : a < n
    · let z : Fin n := ⟨a,ha⟩
      exact (h z).symm.trans (count_rowWord z f).symm
    · rw [List.count_eq_zero.mpr (fun mem => ha (bounded _ mem)),
           List.count_eq_zero.mpr (fun mem => ha (row_upper f _ mem))]
  · intro h z
    exact (count_rowWord z f).symm.trans (h z.val).symm

private theorem row_covers (v : Word) {r n : ℕ} (hlen : v.length = r) (h : ∀ a ∈ v, a < n) :
    ∃ f : Fin r → Fin n, rowWord f = v := by
  subst r
  let f := fun (i : Fin v.length) => (⟨v[i.val],h _ (List.getElem_mem i.isLt)⟩ : Fin n)
  exact ⟨f,List.ofFn_getElem⟩

/-- Finite row assignments with the requested counts give exactly the words
emitted by the source loop. Encoding the assignments is injective. -/
theorem trace_assignment_image {r : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace r powers ws) (fits : powers.sum ≤ r) :
    let first := seed 0 ((r-powers.sum) :: powers)
    ws.toFinset = (univ.filter (fun f : Fin r → Fin (powers.length+1) => hasCounts first f)).image rowWord := by
  classical
  dsimp only
  let first := seed 0 ((r-powers.sum) :: powers)
  have upper : ∀ a ∈ first, a < powers.length+1 := by simpa [first] using seed_upper 0 ((r-powers.sum)::powers)
  have len : first.length = r := by simp [first,seed_length,Nat.sub_add_cancel fits]
  ext v
  rw [List.mem_toFinset,(packet_trace_exact run).2,Finset.mem_image]
  constructor
  · rintro ⟨_,hv⟩
    obtain ⟨f,ef⟩ := row_covers v (hv.length_eq.symm.trans len) (fun a ha => upper a (hv.mem_iff.mpr ha))
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,(hasCounts_iff upper f).mpr (ef ▸ hv)⟩,ef⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨fits,(hasCounts_iff upper f).mp (mem_filter.mp hf).2⟩

/-- A row-dependent product may be used as term. Even cancellations in a
finite ring preserve this equality. -/
theorem stream_sum_eq {R : Type*} [AddCommMonoid R] (term : Word → R)
    {r : ℕ} {powers : List ℕ} {ws : List Word} (run : PacketTrace r powers ws) (fits : powers.sum ≤ r) :
    (ws.map term).sum =
      ∑ f ∈ univ.filter (fun f : Fin r → Fin (powers.length+1) =>
        hasCounts (seed 0 ((r-powers.sum)::powers)) f), term (rowWord f) := by
  classical
  have sumList (l : List Word) (hn : l.Nodup) : (l.map term).sum = ∑ v ∈ l.toFinset, term v := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨na,nd⟩ := List.nodup_cons.mp hn
      simp [ih nd,na]
  rw [sumList ws (packet_trace_exact run).1,trace_assignment_image run fits]
  apply sum_image
  exact rowWord_inj.injOn

attribute [-instance] Nat.decidableForallFin in
/-- Exact visit count in the same multinomial used by histogram_word_count. -/
theorem trace_multinomial {r : ℕ} {powers : List ℕ} {ws : List Word}
    (run : PacketTrace r powers ws) (fits : powers.sum ≤ r) :
    let first := seed 0 ((r-powers.sum)::powers)
    let d : Fin (powers.length+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun z => first.count z.val)
    ws.length = d.multinomial := by
  classical
  let first := seed 0 ((r-powers.sum)::powers)
  let d : Fin (powers.length+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun z => first.count z.val)
  have eq : ws.length = if d.sum (fun _ m => m) = r then d.multinomial else 0 := by
    rw [← List.toFinset_card_of_nodup (packet_trace_exact run).1,trace_assignment_image run fits,
        Finset.card_image_of_injective _ rowWord_inj]
    have count := histogram_word_count (Row:=Fin r) d
    rw [Fintype.card_fin] at count
    rw [← count]
    exact congrArg Finset.card (@Finset.filter_congr _ _ _ _ _ _ (fun _ _ => Iff.rfl))
  have mem := ((packet_trace_exact run).2 first).mpr ⟨fits,.refl _⟩
  have pos := List.length_pos_of_mem mem
  change ws.length = d.multinomial
  split at eq
  · exact eq
  · omega


private theorem seed_count (d : ℕ) (ks : List ℕ) (j : ℕ) :
    (seed d ks).count (d+j) = (ks[j]?).getD 0 := by
  induction ks generalizing d j with
  | nil => simp [seed]
  | cons k ks ih =>
    cases j with
    | zero =>
      have hz := List.count_eq_zero.mpr (fun h => Nat.not_succ_le_self d (seed_lower (d+1) ks d h))
      simp [seed,hz]
    | succ j =>
      have ne : d ≠ d+(j+1) := by omega
      have ne' : d+(j+1) ≠ d := Ne.symm ne
      simpa [seed,ne,ne',List.count_replicate,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (d+1) j

private theorem positive_counts {r : ℕ} (ps : List ℕ) (f : Fin r → Fin (ps.length+1)) :
    (∀ z : Fin ps.length, histogram f z.succ = ps[z.val]) ↔
      ps.sum ≤ r ∧ hasCounts (seed 0 ((r-ps.sum)::ps)) f := by
  have count0 := seed_count 0 ((r-ps.sum)::ps) 0
  simp only [Nat.zero_add,List.getElem?_cons_zero,Option.getD_some] at count0
  have countS (z : Fin ps.length) :
      (seed 0 ((r-ps.sum)::ps)).count z.succ.val = ps[z.val] := by
    simpa [z.isLt] using seed_count 0 ((r-ps.sum)::ps) (z.val+1)
  constructor
  · intro pos
    have total := histogram_weight (fun _ : Fin (ps.length+1) => 1) f
    rw [Fin.sum_univ_succ] at total
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at total
    simp_rw [pos] at total
    have sum : (∑ z : Fin ps.length, ps[z.val]) = ps.sum := by rw [← List.sum_ofFn,List.ofFn_getElem]
    rw [sum] at total
    refine ⟨by omega,?_⟩
    intro z
    refine Fin.cases ?_ (fun j => (pos j).trans (countS j).symm) z
    change histogram f 0 = (seed 0 ((r-ps.sum)::ps)).count 0
    omega
  · exact fun h z => (h.2 z.succ).trans (countS z)

open MvPolynomial

/-- Digit zero selects the constant monomial. Digit j+1 selects X_j. -/
noncomputable def digitDegree {n : ℕ} : Fin (n+1) → (Fin n →₀ ℕ) :=
  Fin.cases 0 (fun z => Finsupp.single z 1)

private theorem degree_count {n r : ℕ} (f : Fin r → Fin (n+1)) (z : Fin n) :
    (∑ i, digitDegree (f i)) z = histogram f z.succ := by
  simp only [Finsupp.finsetSum_apply,histogram,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  induction f i using Fin.cases with
  | zero => simp [digitDegree,(Fin.succ_ne_zero z).symm]
  | succ j => simp [digitDegree,Finsupp.single_apply,eq_comm]

/-- Coefficient of the product of the original affine rows, with no
homogenizing variable and including impossible requests. -/
theorem affine_coefficient {R : Type*} [CommSemiring R] {r : ℕ} (ps : List ℕ)
    (a : Fin r → ℕ → R) {ws : List Word} (run : PacketTrace r ps ws) :
    (ws.map (fun w => ∏ i : Fin r, a i (digit w i.val))).sum =
      (∏ i : Fin r, ∑ j : Fin (ps.length+1), monomial (digitDegree j) (a i j.val) : MvPolynomial (Fin ps.length) R).coeff
        (Finsupp.equivFunOnFinite.symm (fun z : Fin ps.length => ps[z.val])) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm (fun z : Fin ps.length => ps[z.val])
  have eq (f : Fin r → Fin (ps.length+1)) : (∑ i, digitDegree (f i)) = d ↔
      ps.sum ≤ r ∧ hasCounts (seed 0 ((r-ps.sum)::ps)) f := by
    rw [← positive_counts]
    exact DFunLike.ext_iff.trans (forall_congr' (fun z => by rw [degree_count]; rfl))
  rw [Fintype.prod_sum,coeff_sum]
  simp_rw [← monomial_sum_prod,coeff_monomial]
  change _ = ∑ f : Fin r → Fin (ps.length+1), if (∑ i, digitDegree (f i)) = d then _ else _
  simp_rw [eq]
  by_cases fits : ps.sum ≤ r
  · rw [stream_sum_eq _ run fits]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    simp [fits,digit,rowWord]
  · have empty : ws = [] := by simpa [PacketTrace,Nat.lt_of_not_ge fits] using run
    simp [empty,fits]

end ModeCount.Packet.Iterator
