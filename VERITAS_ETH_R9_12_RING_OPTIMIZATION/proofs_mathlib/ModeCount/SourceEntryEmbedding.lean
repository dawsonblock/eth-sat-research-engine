import ModeCount.SourceEntry

namespace ModeCount.SourceEntry
open Packet Finset
open scoped Classical

variable {E G P A B : Type*} [CommRing A] [CommRing B]
    [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
    {V : G → Type*} [∀ g, Fintype (V g)]
    {Rows Tags : G → P → Type*} [∀ g k, Fintype (Rows g k)] [∀ g k, DecidableEq (Rows g k)]
    [∀ g k, Fintype (Tags g k)] [∀ g k, DecidableEq (Tags g k)]
    (label : E → G) (packet : E → P)
    (vertex : ∀ g, {e // label e = g} → V g)
    (oldTensor : ∀ g v, ({e // vertex g e = v} → Bool) → A)
    (entries : ∀ g k, ({e : {e // label e=g} // packet e.val=k} → Bool) →
      Rows g k → Option (Tags g k) → A)
    (owner : ∀ g k, Tags g k → G)
    (forms : ∀ g k z, ({e : {e // label e=owner g k z} // packet e.val=k} → Bool) → A)
    {p : ℕ} (b : Tuple Rows Tags p) (s : G) (k : P)
    (bits : {e : {e // label e=s} // packet e.val=k} → Bool)

/-- Run the coefficient and source products entirely on scalar entries and embed
the result once, as done by r.embed. No injectivity assumption is needed. -/
theorem scalar_packet_embed (emb : A →+* B) {n h : ℕ} (rows : Fin n ≃ Rows s k)
    (allTags : Fin h ≃ Σ g, Tags g k) :
    emb (packetValue label packet entries owner forms b s k bits rows allTags) =
      (constructChild label packet vertex (fun g v y => emb (oldTensor g v y))
        (fun g k y r t => emb (entries g k y r t)) owner
        (fun g k z y => emb (forms g k z y)) p b s).packetEntry k bits := by
  rw [packetValue_eq label packet vertex oldTensor entries owner forms b s k bits rows allTags]
  simp only [constructChild,rowChoices_eq,coefficient,map_mul,map_sum,map_prod,map_pow]
  congr 1
  apply prod_congr rfl; intro g _
  apply prod_congr rfl; intro z _
  apply congrArg (· ^ (b g k z).val)
  change emb (if o : owner g k z=s then forms g k z (o.symm ▸ bits) else 1) =
    (if o : owner g k z=s then emb (forms g k z (o.symm ▸ bits)) else 1)
  split_ifs <;> simp

end ModeCount.SourceEntry
