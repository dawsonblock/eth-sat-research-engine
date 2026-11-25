import ModeCount.DirectedLayout
import ModeCount.PaddedChannels
import ModeCount.Divisibility
import Mathlib.Data.List.NodupEquivFin

namespace ModeCount.DirectedLayout.Layout
open Packet PythonOdometer Finset
open scoped Classical

variable {E G : Type*} {q : ℕ} [DecidableEq G] (d : Layout E (Fin q) G)

def active := (List.finRange q).filter (fun k => d.pair k false ≠ d.pair k true)
private def activeRank : Fin d.active.length ≃ {k // d.pair k false ≠ d.pair k true} :=
  (List.Nodup.getEquiv _ ((List.nodup_finRange q).filter _)).trans
    (Equiv.subtypeEquivRight (by intro k; simp [active]))

private theorem distinct {k : Fin q} (v : d.Slots) :
    d.source k v ≠ d.target k v ↔ d.pair k false ≠ d.pair k true := by
  unfold source target
  cases d.orientation v.val <;> simp [ne_comm]

abbrev Channel (n : ℕ) := Σ g : G, Σ k : Fin q, d.Tile g k × Fin n

/-- Mode(index) resolves two divmod pairs. Its inverse is exactly the index
read by packet_modes. Target and source follow the high bit of the residue. -/
def decode (n : ℕ) : Fin (n * (d.active.length*2^(d.i+1))) ≃ d.Channel n :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin n)).prodCongr finProdFinEquiv.symm)).trans
    (((Equiv.refl (Fin n)).prodCongr (d.activeRank.prodCongr (Equiv.refl d.Slots))).trans
    { toFun := fun ⟨b,k,v⟩ =>
        ⟨d.target k.val v,k.val,⟨v,rfl,(d.distinct v).2 k.property⟩,b⟩
      invFun := fun ⟨g,k,v,b⟩ =>
        (b,⟨k,(d.distinct v.val).1 (by rw [v.property.1]; exact v.property.2)⟩,v.val)
      left_inv := by rintro ⟨b,k,v⟩; rfl
      right_inv := by
        rintro ⟨g,k,⟨v,h,ne⟩,b⟩
        subst g
        rfl })

theorem exponent (n : ℕ) (j : Fin (n*(d.active.length*2^(d.i+1)))) :
    (d.decode n j).2.2.2.val = j.val / (d.active.length*2^(d.i+1)) := rfl

theorem packet_index (n : ℕ) (b : Fin n) (rank : Fin d.active.length) (v : d.Slots) :
    ((d.decode n).symm ⟨d.target (d.activeRank rank).val v,(d.activeRank rank).val,
      ⟨v,rfl,(d.distinct v).2 (d.activeRank rank).property⟩,b⟩).val =
    b.val*(d.active.length*2^(d.i+1))+rank.val*2^(d.i+1)+v.val := by
  change v.val + 2^(d.i+1)*((d.activeRank.symm (d.activeRank rank)).val) +
    (d.active.length*2^(d.i+1))*b.val = _
  rw [Equiv.symm_apply_apply]; ring

end ModeCount.DirectedLayout.Layout

namespace ModeCount.PythonOdometer
open Finset Packet
open scoped Classical

/-- Equivalence, not just cardinality, between the stream's actual positions
and natural exponent functions subject to the strict valuation budget. -/
noncomputable def vectorEquiv {n : ℕ} (w : Fin n → ℕ) (hw : ∀ j,0<w j) (p : ℕ) :
    {a : Fin n → ℕ // (∑ j, w j*a j)<p} ≃ {v // v∈enum (List.ofFn w) p} := by
  have pos : ∀ v∈List.ofFn w, 0<v := by simpa [List.mem_ofFn] using hw
  let enc := fun (a : {a : Fin n → ℕ // (∑ j, w j*a j)<p}) =>
    (⟨List.ofFn a.val,(mem_enum pos).2 ⟨by simp,by simpa [wsum_ofFn] using a.property⟩⟩ :
      {v // v∈enum (List.ofFn w) p})
  apply Equiv.ofBijective enc
  constructor
  · intro a b h
    exact Subtype.ext (List.ofFn_inj.1 (congrArg Subtype.val h))
  · rintro ⟨v,hv⟩
    obtain ⟨len,hfit⟩ := (mem_enum pos).1 hv
    simp only [List.length_ofFn] at len
    let fn := fun j : Fin n => v.get (j.cast len.symm)
    have rebuild : List.ofFn fn = v := by
      apply List.ext_getElem
      · simp [len]
      · intro j hj hv; simp [fn]
    have fit : (∑ j, w j*fn j)<p := by rwa [← wsum_ofFn,rebuild]
    exact ⟨⟨fn,fit⟩,Subtype.ext rebuild⟩

variable {G P : Type*} [Fintype G] [Fintype P] {Rows Tags : G → P → Type*}
  [∀ g k, Fintype (Rows g k)] [∀ g k, Fintype (Tags g k)]

/-- Changing from the flat slot order to the formal dependent packet tuple
preserves its full weighted budget and its coefficient at every address. -/
noncomputable def groupedEquiv {n : ℕ} (code : Fin n ≃ (Σ g, Σ k, Tags g k))
    (w : ∀ g k, Tags g k → ℕ) (hw : ∀ g k z,0<w g k z) (p : ℕ) :
    {b : Tuple Rows Tags p // (∑ g, ∑ k, Packet.cost (w g k) (b g k)) < p} ≃
    {v // v∈enum (List.ofFn (fun j => w (code j).1 (code j).2.1 (code j).2.2)) p} := by
  classical
  let wt := fun j => w (code j).1 (code j).2.1 (code j).2.2
  let read := fun (b : ∀ g k, Tags g k → ℕ) j => b (code j).1 (code j).2.1 (code j).2.2
  have weightEq (b : ∀ g k, Tags g k → ℕ) :
      (∑ j, wt j*read b j) = ∑ g, ∑ k, ∑ z, b g k z*w g k z := by
    let term := fun z : (Σ g, Σ k, Tags g k) => b z.1 z.2.1 z.2.2 * w z.1 z.2.1 z.2.2
    calc (∑ j, wt j*read b j) = ∑ z, term z :=
           Fintype.sum_equiv code _ term (fun j => Nat.mul_comm _ _)
         _ = _ := by simp only [Fintype.sum_sigma,term]
  refine (budgetEquiv (Rows:=Rows) p w hw).trans (Equiv.trans ?_ (vectorEquiv wt
    (fun j => hw _ _ _) p))
  exact
    { toFun := fun b => ⟨read b.val,(weightEq b.val).symm ▸ b.property⟩
      invFun := fun v =>
        ⟨fun g k z => v.val (code.symm ⟨g,k,z⟩),by
          rw [← weightEq]
          simpa [read] using v.property⟩
      left_inv := by
        intro b
        apply Subtype.ext
        funext g k z
        let value := fun v : (Σ g, Σ k, Tags g k) => b.val v.1 v.2.1 v.2.2
        exact congrArg value (code.apply_symm_apply ⟨g,k,z⟩)
      right_inv := by intro v; apply Subtype.ext; funext j; simp [read] }

end ModeCount.PythonOdometer
