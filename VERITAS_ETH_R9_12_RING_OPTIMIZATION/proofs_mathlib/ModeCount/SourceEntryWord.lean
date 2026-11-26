import ModeCount.SourceEntry
import ModeCount.CanonicalEntry

namespace ModeCount.SourceEntry
open Packet Creation Hermite
open scoped Polynomial

/-- Read the output from the concrete digit iteration at creation precision
and compare it with the frozen *constructed child's* word at any later precision. -/
theorem packetWord_eq {F : twoIntegral[X]} (hf : F.Monic) (ell p q : ℕ) (pq : p≤q)
    [Nontrivial (Residue p)] [Nontrivial (AdjoinRoot (F.map (reduceScalar p)))]
    [Nontrivial (AdjoinRoot F)]
    {E G P : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
    [Fintype P] [DecidableEq P] {V : G → Type*} [∀ g, Fintype (V g)]
    {Rows Tags : G → P → Type*} [∀ g k, Fintype (Rows g k)] [∀ g k, DecidableEq (Rows g k)]
    [∀ g k, Fintype (Tags g k)] [∀ g k, DecidableEq (Tags g k)]
    (label : E → G) (packet : E → P)
    (vertex : ∀ g, {e // label e = g} → V g)
    (oldTensor : ∀ g v, ({e // vertex g e = v} → Bool) → RingUV (F.map (reduceScalar p)) ell)
    (entries : ∀ g k, ({e : {e // label e=g} // packet e.val=k} → Bool) →
      Rows g k → Option (Tags g k) → RingUV (F.map (reduceScalar p)) ell)
    (owner : ∀ g k, Tags g k → G)
    (forms : ∀ g k z, ({e : {e // label e=owner g k z} // packet e.val=k} → Bool) →
      RingUV (F.map (reduceScalar p)) ell)
    (b : Tuple Rows Tags p) (s : G) (k : P)
    (bits : {e : {e // label e=s} // packet e.val=k} → Bool)
    {n h : ℕ} (rows : Fin n ≃ Rows s k) (allTags : Fin h ≃ Σ g, Tags g k) (v u : ℕ) :
    let ext := packetValue label packet entries owner forms b s k bits rows allTags
    let frozen := packetLift hf ell p
      ((constructChild label packet vertex oldTensor entries owner forms p b s).packetEntry k bits)
    (canonicalWord p (coordinate (hf.map (reduceScalar p)) ext v u)).val =
      (canonicalWord q (coordinate (hf.map (reduceScalar q))
        (reduceUV (reduceScalar q) F ell frozen) v u)).val := by
  dsimp only
  rw [packetValue_eq label packet vertex oldTensor entries owner forms b s k bits rows allTags]
  exact (packetLift_higher hf ell p q pq _ v u).symm

end ModeCount.SourceEntry
