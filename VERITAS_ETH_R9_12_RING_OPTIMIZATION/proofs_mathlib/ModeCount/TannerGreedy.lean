import ModeCount.TannerChecks
import ModeCount.SparseGroupedGreedy

namespace ModeCount.TannerGreedy
open Finset GreedyHashes ClauseParity SparseGreedyCount TannerChecks TannerWalsh
open scoped Classical
noncomputable section
variable {n m c l d : ℕ}

def asRow (mask : Finset (Fin m)) : Row m :=
  (List.finRange m,(List.finRange m).map fun j => decide (j∈mask))

private theorem parity_bits (js : List (Fin m)) (v p : Fin m → Bool) :
    parity (js.map v) (js.map p) = decide (((js.filter (fun i => v i && p i)).length)%2=1) := by
  induction js with
  | nil => rfl
  | cons a js ih =>
    change ((v a && p a) ^^ parity (js.map v) (js.map p))=_
    rw [ih]
    cases hv : v a <;> cases hp : p a <;> simp [hv,hp,List.filter_cons]
    generalize (js.filter (fun i => v i && p i)).length=k
    by_cases even : k%2=1
    · simp [even,show (k+1)%2≠1 by omega]
    · simp [even,show (k+1)%2=1 by omega]

def support (v : Fin m → Bool) := univ.filter (fun j => v j=true)

private theorem filter_length (p : Fin m → Bool) :
    ((List.finRange m).filter p).length=(univ.filter (fun j => p j=true)).card := by
  let xs := (List.finRange m).filter p
  have unique : xs.Nodup := (List.nodup_finRange m).filter _
  have eq : xs.toFinset = univ.filter (fun j => p j=true) := by ext; simp [xs]
  rw [←eq,List.toFinset_card_of_nodup unique]

theorem passes_mask (v : Fin m → Bool) (mask : Finset (Fin m)) :
    passes v (asRow mask)=true ↔ Even (support v∩mask).card := by
  unfold passes asRow
  simp only [parity_bits,filter_length]
  have eq : univ.filter (fun j => (v j && decide (j∈mask))=true) = support v∩mask := by
    ext; simp [support]
  rw [eq]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.even_iff]
  omega

def initial (s : Fin d → Word l) (rows : Fin c → Ports d) (room : m≤2^l*d) : List (Row m) :=
  [false,true].flatMap fun side => (List.finRange (2^l)).flatMap fun u =>
    (List.finRange c).map fun r => asRow (mask room s side (PacketAddress.bits l u) (rows r))

theorem member (s : Fin d → Word l) (rows : Fin c → Ports d) (room : m≤2^l*d)
    (side : Bool) (u : Word l) (r : Fin c) :
    asRow (mask room s side u (rows r))∈initial s rows room := by
  have h : side∈[false,true] := by cases side <;> simp
  exact List.mem_flatMap.mpr ⟨side,h,List.mem_flatMap.mpr ⟨(PacketAddress.bits l).symm u,
    List.mem_finRange _,List.mem_map.mpr ⟨r,List.mem_finRange _,by simp⟩⟩⟩

/-- Every surviving false assignment is a nonzero shortened codeword. Its
proved weight supplies the exact premise of the actual grouped greedy score. -/
theorem signed_count {B mu : ℕ} (hb : 0<B) (hm : 0 < mu) (hd : 0<d) (hn : 0<n)
    (room : m≤2^l*d) {s : Fin d → Word l} {rows : Fin c → Ports d}
    (bias : Biased s (100*B*mu)) (localOK : validLocal d (100*B*mu) rows)
    (pos : Fin m → List (Fin n)) (neg : Fin m → Monomial n)
    (order : List (Index m (20000*B^2*mu^2))) (hne : order≠[]) (all : ∀ j,j∈order)
    (size : ℕ) (hs : 2 ≤ size) (strong : Bool) :
    let terms := fun j => expand (pos j) [neg j]
    let query := fun indices => SparseGroupedGreedy.score (initial s rows room) terms indices size hs strong
    query (rounds order hne query (3*n))=
      (univ.filter fun x : Assignment n => ∀ j,¬((∀ i∈pos j,i∉x) ∧ (∀ i∈neg j,i∈x))).card := by
  let terms := fun j => expand (pos j) [neg j]
  let base := initial s rows room
  let P := 20000*B^2*mu^2
  have dist (x : Assignment n) (hx : x∈bad terms base) :
      m ≤ P*((List.finRange m).map (violation terms x)).count true := by
    let v := violation terms x
    have ac := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have nz : (support v).Nonempty := by
      have fail := (mem_sdiff.mp hx).2
      simp only [good,mem_filter,mem_univ,true_and,not_forall] at fail
      obtain ⟨j,hj⟩ := fail
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa [v] using hj⟩⟩
    have weight := distance hb hm hd room bias localOK (support v) nz
      (fun side u r => (passes_mask v _).mp (ac _ (member s rows room side u r)))
    have cnt : ((List.finRange m).map v).count true=(support v).card := by
      rw [List.count_eq_length_filter,List.filter_map]
      simpa [support,Function.comp_def] using filter_length v
    simpa only [v,←cnt] using weight
  let query := fun idx : List (Index m P) => SparseGroupedGreedy.score base terms idx size hs strong
  have eq : query=SparseGreedyCount.score terms base := by
    funext idx
    simp [query,SparseGroupedGreedy.score,SparseGreedyCount.score,SparseSourceGroups.exact_count,
      SparseQueryValue.stored_exact_count]
  change query (rounds order hne query (3*n))=_
  rw [eq, SparseGreedyCount.exact_count terms base hn (by dsimp [P]; positivity) dist order hne all]
  apply congrArg card
  ext x
  simp [good,terms,violation,clause_value,truth]

end
end ModeCount.TannerGreedy
