import ModeCount.RawDeformation

namespace ModeCount.Creation
open Finset Polynomial AdjoinRoot Packet Hermite
open scoped Polynomial

private theorem extension_surjective {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q) (F : A[X]) :
    Function.Surjective (extensionMap q F) := by
  intro x
  obtain ⟨f,rfl⟩ := mk_surjective x
  obtain ⟨g,rfl⟩ := Polynomial.map_surjective q hq f
  refine ⟨mk F g,?_⟩
  rw [extensionMap,AdjoinRoot.map, lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

theorem reduceUV_surjective {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q) (F : A[X]) (ell : ℕ) :
    Function.Surjective (reduceUV q F ell) := by
  intro x
  obtain ⟨f,rfl⟩ := mk_surjective x
  obtain ⟨g,rfl⟩ := Polynomial.map_surjective _ (extension_surjective q hq F) f
  refine ⟨mk _ g,?_⟩
  rw [reduceUV,AdjoinRoot.map,lift_mk,← Polynomial.eval₂_map,← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def,AdjoinRoot.aeval_eq]

/-- Changing rings commutes with the full occurrence-indexed contraction. -/
def mapNetwork {E V Q A B : Type*} (H : ChildNetwork E V Q A) (q : A → B) :
    ChildNetwork E V Q B where
  vertex := H.vertex
  packet := H.packet
  oldEntry := fun v y => q (H.oldEntry v y)
  packetEntry := fun k x => q (H.packetEntry k x)

theorem contract_map {E V Q A B : Type*} [Fintype E] [DecidableEq E] [Fintype V] [Fintype Q]
    [CommRing A] [CommRing B] (H : ChildNetwork E V Q A) (q : A →+* B) :
    (mapNetwork H q).contract = q H.contract := by
  simp [ChildNetwork.contract,mapNetwork,map_sum,map_prod]

/-- Any lift at child creation precision preserves the required contraction
after reduction, even when the lifted network is visited at higher precision. -/
theorem contraction_of_lift {A B E V Q : Type*} [Fintype E] [DecidableEq E] [Fintype V] [Fintype Q]
    [CommRing A] [CommRing B] (q : A →+* B) (lift : B → A) (sectionLaw : Function.RightInverse lift q)
    (H : ChildNetwork E V Q B) : q (mapNetwork H lift).contract = H.contract := by
  rw [← contract_map]
  simp [ChildNetwork.contract,mapNetwork,sectionLaw _]

/-- Fill the two monic bases from scalar coordinates. -/
noncomputable def assemble {A : Type*} [CommRing A] {F : A[X]} (h : F.Monic)
    (ell : ℕ) (f : ℕ → ℕ → A) : RingUV F ell :=
  (powerBasisAux' ((monic_X (R := AdjoinRoot F)).pow ell)).equivFun.symm fun v =>
    (powerBasisAux' h).equivFun.symm fun u => f v.val u.val

theorem assemble_coordinate {A : Type*} [CommRing A] {F : A[X]} (h : F.Monic)
    {ell : ℕ} (x : RingUV F ell) :
    assemble h ell (coordinate h x) = x := by
  let bv := powerBasisAux' ((monic_X (R := AdjoinRoot F)).pow ell)
  let bu := powerBasisAux' h
  apply bv.equivFun.injective
  rw [assemble]
  change bv.equivFun (bv.equivFun.symm _) = _
  rw [bv.equivFun.apply_symm_apply]
  funext v
  apply bu.equivFun.injective
  rw [bu.equivFun.apply_symm_apply]
  rfl

end ModeCount.Creation
