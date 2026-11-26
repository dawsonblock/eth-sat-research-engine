import ModeCount.SourceEntryIndex
import ModeCount.ConstructedChild

namespace ModeCount.SourceEntry
open Packet Finset
open scoped Classical

/-- The inner column loop adds a kernel value only for a set column bit,
including when distinct column occurrences share an endpoint. -/
theorem column_sum {Col A : Type*} [Fintype Col] [CommRing A] {n : ℕ}
    (order : Fin n ≃ Col) (bit : Col → Bool) (kernel : Col → A) :
    (List.ofFn fun i => if bit (order i) then kernel (order i) else 0).sum =
      ∑ c, kernel c * (Bool.toNat (bit c) : A) := by
  rw [List.sum_ofFn]; apply Fintype.sum_equiv order
  intro i; cases bit (order i) <;> simp

/-- Both extracted affine row expressions agree with the Cauchy row term.
The normalized kernel value and unit inverse have their mathematical meanings here. -/
theorem row_factor {A T : Type*} [CommRing A] (S : Finset ℤ) (K i p w : ℕ)
    (t : ℤ) (z invOdd : A) (offset : T → ℤ) (bit : Bool) (loc : A)
    (opt : Option (T × Fin (p-w))) :
    (match opt with
     | none => SourceEntryExpr.constant bit loc
     | some (tile,b) => SourceEntryExpr.signedTerm bit
          (Normalized.value S K t (offset tile) z invOdd *
            ((2:A)^(i+1-val2 (t-offset tile)) *
              Ring.inverse (Normalized.factor K t (offset tile) z))^b.val)) =
    rowTerm S K i p w t z invOdd offset bit loc opt := by cases opt <;> rfl

private theorem filtered_product {T A : Type*} [CommMonoid A] (keep : T → Bool) (f : T → A)
    (xs : List T) :
    ((xs.filter keep).map f).prod = (xs.map (fun x => if keep x then f x else 1)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h,ih]

variable {E G P A : Type*} [CommRing A] [Fintype E] [DecidableEq E]
    [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
    {V : G → Type*} [∀ g, Fintype (V g)]
    {Rows Tags : G → P → Type*} [∀ g k, Fintype (Rows g k)] [∀ g k, DecidableEq (Rows g k)]
    [∀ g k, Fintype (Tags g k)] [∀ g k, DecidableEq (Tags g k)]
    (label : E → G) (packet : E → P)
    (vertex : ∀ g, {e // label e = g} → V g)
    (oldTensor : ∀ g v, ({e // vertex g e = v} → Bool) → A)
    (entries : ∀ g k, ({e : {e // label e = g} // packet e.val = k} → Bool) →
      Rows g k → Option (Tags g k) → A)
    (owner : ∀ g k, Tags g k → G)
    (forms : ∀ g k z, ({e : {e // label e = owner g k z} // packet e.val = k} → Bool) → A)
    {p : ℕ} (b : Tuple Rows Tags p) (s : G) (k : P)
    (bits : {e : {e // label e=s} // packet e.val=k} → Bool)

private def atOwner (idx : Σ g, Tags g k) : A :=
  if h : owner idx.1 k idx.2=s then forms idx.1 k idx.2 (h.symm ▸ bits) else 1

/-- The sourced-mode traversal at a packet, in an arbitrary complete tag order.
It skips zero powers and modes sourced at other groups. -/
noncomputable def sourceFactor {h : ℕ} (order : Fin h ≃ Σ g, Tags g k) : A :=
  (((List.ofFn order).filter (fun idx =>
    decide (0 < (b idx.1 k idx.2).val ∧ owner idx.1 k idx.2=s))).map (fun idx =>
      atOwner label packet owner forms s k bits idx ^ (b idx.1 k idx.2).val)).prod

private theorem sourceFactor_prod {h : ℕ} (order : Fin h ≃ Σ g, Tags g k) :
    sourceFactor label packet owner forms b s k bits order =
      ∏ g, ∏ z, atOwner label packet owner forms s k bits ⟨g,z⟩ ^ (b g k z).val := by
  rw [sourceFactor,filtered_product,List.map_ofFn,List.prod_ofFn]
  rw [← Fintype.prod_sigma (fun idx : (Σ g, Tags g k) =>
    atOwner label packet owner forms s k bits idx ^ (b idx.1 k idx.2).val)]
  apply Fintype.prod_equiv order
  intro j
  dsimp only [Function.comp_apply]
  by_cases owned : owner (order j).1 k (order j).2=s
  · by_cases positive : 0 < (b (order j).1 k (order j).2).val
    · simp [positive,owned]
    · have hz : (b (order j).1 k (order j).2).val = 0 := by omega
      simp [hz]
  · simp [owned,atOwner]

noncomputable def packetValue {n h : ℕ} (rows : Fin n ≃ Rows s k)
    (allTags : Fin h ≃ Σ g, Tags g k) : A :=
  let src := sourceFactor label packet owner forms b s k bits allTags
  if src=0 then 0 else SourceEntryExpr.finish
    (sourceCoefficient (b s k) rows (selectedOrder (fun g => b g k) s allTags) (entries s k bits)) src

/-- With exact local kernel entries and source forms, the ordered digit loop,
positive source modes, and zero shortcut evaluate the constructed packet tensor. -/
theorem packetValue_eq {n h : ℕ} (rows : Fin n ≃ Rows s k)
    (allTags : Fin h ≃ Σ g, Tags g k) :
    packetValue label packet entries owner forms b s k bits rows allTags =
      (constructChild label packet vertex oldTensor entries owner forms p b s).packetEntry k bits := by
  rw [packetValue]
  rw [sourceCoefficient_eq,sourceFactor_prod]
  simp only [constructChild,rowChoices_eq,SourceEntryExpr.finish]
  let src := ∏ g, ∏ z, atOwner label packet owner forms s k bits ⟨g,z⟩ ^ (b g k z).val
  let coeff := coefficient p (entries s k bits) (b s k)
  change (if src=0 then 0 else coeff*src)=coeff*src
  split_ifs with hz
  · rw [hz, mul_zero]
  · rfl

end ModeCount.SourceEntry
