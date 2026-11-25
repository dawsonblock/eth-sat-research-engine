import ModeCount.NetworkSample
import ModeCount.Multiplicity

namespace ModeCount.RawLayout
open Finset Packet Real
open scoped Classical

variable {E P G : Type*} [Fintype E] [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]
variable (rg cg : E → G) (pkt : E → P) (sl : E → ℕ) (i p w : ℕ)

/-- A tag in the actual child sum, carrying its target, packet, source
and residue. Only an occupied foreign tile has such a tag. -/
abbrev ActualTag := Σ g : G, Σ k : P, Tile cg pkt sl i g k × Fin (p-w)
private def tagWeight (z : ActualTag cg pkt sl i p w) := w+z.2.2.2.val

private theorem mult_bound (k : ℕ) :
    Fintype.card {z : ActualTag cg pkt sl i p w // tagWeight cg pkt sl i p w z=k} ≤
    Fintype.card G*Fintype.card P*Fintype.card G*2^(i+1) := by
  let code := fun z : {z : ActualTag cg pkt sl i p w // tagWeight cg pkt sl i p w z=k} =>
    (z.val.1,z.val.2.1,z.val.2.2.1.val)
  have hinj : Function.Injective code := by
    rintro ⟨⟨g,k₁,l,b⟩,hx⟩ ⟨⟨g',k₂,l',b'⟩,hy⟩ he
    change (g,k₁,l.val)=(g',k₂,l'.val) at he
    obtain ⟨rfl,rfl,h⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have hl : l=l' := Subtype.ext h
    subst l'
    change w+b.val = k at hx
    change w+b'.val = k at hy
    have hb : b=b' := Fin.ext (by omega)
    subst b'; rfl
  simpa [mul_assoc] using Fintype.card_le_of_injective code hinj

private theorem weighted_list {Z : Type*} (zs : List Z) (f g : Z → ℕ) :
    wsum (zs.map f) (zs.map g) = (zs.map (fun z => g z*f z)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [wsum,ih,Nat.mul_comm]

/-- Cardinality of the exact filtered domain in networkSampleWith. The
proof injects each tuple into the proved positive-weight enumerator. -/
theorem retained_count (hw : 0<w) (hp : 0<p) (hG : 0<Fintype.card G) (hP : 0<Fintype.card P) :
    ((retained rg cg pkt sl i p w).card : ℝ) ≤
    exp (π * √(2*(Fintype.card G*Fintype.card P*Fintype.card G*2^(i+1) : ℕ)*p/3)) := by
  classical
  let Z := ActualTag cg pkt sl i p w
  let zs := (univ : Finset Z).toList
  let weight := tagWeight cg pkt sl i p w
  let ws := zs.map weight
  have pos : ∀ v ∈ ws, 1≤v := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    exact hw.trans_le (Nat.le_add_right _ _)
  have count (k : ℕ) : ws.count k ≤ Fintype.card G*Fintype.card P*Fintype.card G*2^(i+1) := by
    have hn : (zs.filter (fun z => weight z = k)).Nodup := (Finset.nodup_toList _).filter _
    rw [show ws.count k = (zs.filter (fun z => weight z=k)).length by
      simp [ws,List.count_eq_countP,List.countP_eq_length_filter,List.filter_map,Function.comp_def,Bool.beq_eq_decide_eq]]
    rw [← List.toFinset_card_of_nodup hn]
    have hset : (zs.filter (fun z => weight z=k)).toFinset = univ.filter (fun z => weight z=k) := by
      ext; simp [zs]
    rw [hset,← Fintype.card_subtype]
    exact mult_bound cg pkt sl i p w k
  let encode := fun (b : ↥(retained rg cg pkt sl i p w)) =>
    zs.map (fun z : Z => (b.val z.1 z.2.1 z.2.2).val)
  have im (b) : encode b ∈ (enum ws p).toFinset := by
    rw [List.mem_toFinset,mem_enum pos]
    refine ⟨by simp [encode,ws],?_⟩
    rw [weighted_list]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
    have h := (mem_filter.mp b.property).2
    simpa [zs,Packet.cost,Fintype.sum_sigma,Z,weight,tagWeight] using h
  have inj : Function.Injective encode := by
    intro b c he
    apply Subtype.ext
    funext g k tag
    apply Fin.ext
    exact List.map_inj_left.mp he (Sigma.mk g (Sigma.mk k tag)) (by simp [zs])
  have hlen := Fintype.card_le_of_injective (fun b => (⟨encode b,im b⟩ : ↥(enum ws p).toFinset))
    (fun b c he => inj (congrArg Subtype.val he))
  have hle : (retained rg cg pkt sl i p w).card ≤ (enum ws p).length := by
    simpa only [Fintype.card_coe, List.toFinset_card_of_nodup (nodup_enum ws p)] using hlen
  exact (show ((retained rg cg pkt sl i p w).card : ℝ) ≤ (enum ws p).length by exact_mod_cast hle).trans
    (length_enum_le pos (by positivity) count hp)



/-- For the 64-group constructor and the node precision bound, the concrete
number of retained tuples satisfies the subexponential branching estimate. -/
theorem retained_paper_bound (rg cg : E → Fin 64) {M a D : ℕ} {u C : ℝ}
    (hw : 0<w) (hp : 0<p) (hP : 0<Fintype.card P) (hD : 0<D)
    (packing : Fintype.card P*2^a ≤ 3*M) (scale : D*2^i=2^a)
    (hu : 0<u) (hC : 0≤C) (precision : (p:ℝ)*u ≤ C*M*D) :
    ((retained rg cg pkt sl i p w).card:ℝ) ≤ exp (128*π*√C*M/√u) := by
  apply (retained_count rg cg pkt sl i p w hw hp (by simp) hP).trans
  apply exp_le_exp.mpr
  let m := 64*Fintype.card P*64*2^(i+1)
  have hmNat : m*D ≤ 24576*M := by
    calc m*D = 8192*(Fintype.card P*2^a) := by dsimp [m]; rw [← scale,pow_succ]; ring
         _ ≤ _ := by omega
  have hm : (m:ℝ)*D ≤ 24576*M := by exact_mod_cast hmNat
  have h1 := mul_le_mul_of_nonneg_left precision (show (0:ℝ) ≤ m by positivity)
  have h2 := mul_le_mul_of_nonneg_left hm (show 0≤C*M by positivity)
  have hsq : 2*(m:ℝ)*p/3 ≤ (128*√C*M/√u)^2 := by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt hC,sq_sqrt hu.le,le_div_iff₀ hu]
    nlinarith
  have hroot := (sqrt_le_sqrt hsq).trans_eq (sqrt_sq (by positivity))
  simp only [Fintype.card_fin]
  calc π*√(2*(m:ℝ)*p/3) ≤ π*(128*√C*M/√u) := by gcongr
       _ = _ := by ring

end ModeCount.RawLayout
