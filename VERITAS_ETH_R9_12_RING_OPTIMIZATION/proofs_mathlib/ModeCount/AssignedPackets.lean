import ModeCount.PacketAddress

namespace ModeCount.PacketAddress
open Finset
open scoped Classical

variable {E V Q : Type*} [Fintype E] [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (H : TensorGraph E V Q) {a h : ℕ}
    (f : V → Fin a → Fin 64) (g : Q → Fin a → Fin 64)

private def directed (e : E) := (f (H.row e),g (H.col e))
private def word (e : E) (i : Fin a) : Pair := (f (H.row e) i,g (H.col e) i)

private noncomputable def rank (e : E) :=
  Fintype.equivFin {x // directed H f g x = directed H f g e} ⟨e,rfl⟩

private theorem class_card (e : E) :
    Fintype.card {x // directed H f g x = directed H f g e} =
    load H univ f g (directed H f g e) := by simp [load,directed,Fintype.card_subtype]

variable (bounded : ∀ γ, load H univ f g γ ≤ h*2^a)

/-- Give each occurrence its own rank within its directed label class. -/
noncomputable def address (e : E) : Key a h × Fin (2^a) :=
  encode (word H f g e) ⟨(rank H f g e).val,
    (rank H f g e).isLt.trans_le ((class_card H f g e).le.trans (bounded _))⟩

theorem address_injective : Function.Injective (address H f g bounded) := by
  intro x y he
  have hz := congrArg decode he
  simp only [address,decode_encode,Prod.mk.injEq,Fin.mk.injEq] at hz
  have hxy : directed H f g x = directed H f g y := by
    apply Prod.ext <;> funext j
    · exact congrArg Prod.fst (congrFun hz.1 j)
    · exact congrArg Prod.snd (congrFun hz.1 j)
  have equalRanks (γ) (x y : {e // directed H f g e = γ})
      (h : (Fintype.equivFin _ x).val = (Fintype.equivFin _ y).val) : x.val=y.val :=
    congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext h))
  apply equalRanks (directed H f g y) ⟨x,hxy⟩ ⟨y,rfl⟩
  have hx (γ) (hγ : directed H f g x = γ) :
      (Fintype.equivFin {e // directed H f g e = γ} ⟨x,hγ⟩).val = (rank H f g x).val := by
    subst γ; rfl
  rw [hx _ hxy]
  exact hz.2

theorem address_orientation (x y : E) (i : Fin a)
    (hk : (address H f g bounded x).1 = (address H f g bounded y).1)
    (hn : f (H.row x) i ≠ g (H.col y) i) :
    (address H f g bounded x).2.val / 2^i.val % 2 =
    (address H f g bounded y).2.val / 2^i.val % 2 :=
  encode_orientation _ _ _ _ i hk hn

/-- Packing all real wire occurrences supplies the precise capacity,
injection, label orientation and inventory used by the active recursion. -/
theorem admissible_packets (a Δ : ℕ)
    (rows : ∀ x, (univ.filter fun e => H.row e=x).card ≤ Δ)
    (cols : ∀ x, (univ.filter fun e => H.col e=x).card ≤ Δ)
    (hm : 2*(Fintype.card (Fin a → Fin 64)^2)^2*Δ ≤ Fintype.card E)
    (hl : 2^a*Fintype.card (Fin a → Fin 64)^2 ≤ Fintype.card E) :
    ∃ (f : V → Fin a → Fin 64) (g : Q → Fin a → Fin 64) (h : ℕ)
      (addr : E → Key a h × Fin (2^a)),
      Function.Injective addr ∧
      (∀ γ, load H univ f g γ ≤ h*2^a) ∧
      Fintype.card (Key a h)*2^a ≤ 3*Fintype.card E ∧
      ∀ x y i, (addr x).1 = (addr y).1 → f (H.row x) i ≠ g (H.col y) i →
        (addr x).2.val/2^i.val%2 = (addr y).2.val/2^i.val%2 := by
  obtain ⟨f,g,Hpad,P,⟨h,hh⟩,hb,hinv,hpack⟩ := packet_count
    (K := Fin a → Fin 64) H univ (show 0<2^a by positivity) rows cols (by simpa using hm) (by simpa using hl)
  have hh' : Hpad = h*2^a := by rw [hh,Nat.mul_comm]
  rw [hh'] at hb hinv
  exact ⟨f,g,h,address H f g hb,address_injective H f g hb,hb,
    by simpa only [key_inventory,← hinv,card_univ] using hpack,
    address_orientation H f g hb⟩

end ModeCount.PacketAddress
