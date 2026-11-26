import ModeCount.CNFPositions
import ModeCount.AdmissiblePath

namespace ModeCount.CNFChain
open SourceCNF Creation
open scoped Classical
noncomputable section

/-- Local port descriptions of a variable. Each link contributes two
distinct row half-wires. -/
abbrev Local (d : ℕ) := Fin d ⊕ (Fin (nodes d-1) × Bool)
def anchor {d : ℕ} : Local d → ℕ
  | .inl i => index d i
  | .inr (b,t) => b.val+t.toNat

private theorem linear (d : ℕ) (hd : 0<d) : nodes d=max 1 (d-2) := by simp [nodes,hd.ne']

def localSlot {d : ℕ} (j : Fin (nodes d)) (e : {l : Local d // anchor l=j.val}) : Fin (min 3 d) := by
  have dj := j.isLt
  have nd : 0<d := by by_contra! z; simp [show d=0 by omega,nodes] at dj
  have form := linear d nd
  rcases e with ⟨i|⟨b,t⟩,h⟩
  · change min (i.val-1) (nodes d-1)=j.val at h
    exact ⟨i.val-j.val,by have := i.isLt; omega⟩
  · have hb := b.isLt
    exact ⟨if t then 0 else 2,by cases t <;> simp <;> omega⟩

def atSlot {d : ℕ} (j : Fin (nodes d)) (q : Fin (min 3 d)) :
    {l : Local d // anchor l=j.val} := by
  have dj := j.isLt
  have hq := q.isLt
  have nd : 0<d := by by_contra! z; simp [show d=0 by omega,nodes] at dj
  by_cases left : q.val=0 ∧ 0<j.val
  · exact ⟨.inr (⟨j.val-1,by omega⟩,true),by simp [anchor]; omega⟩
  by_cases right : q.val=2 ∧ j.val+1<nodes d
  · exact ⟨.inr (⟨j.val,by omega⟩,false),by simp [anchor]⟩
  · have form := linear d nd
    exact ⟨.inl ⟨j.val+q.val,by omega⟩,by simp only [anchor,index]; omega⟩

private theorem localSlot_val {d : ℕ} (j : Fin (nodes d)) (e : {l : Local d // anchor l=j.val}) :
    (localSlot j e).val = e.val.elim (fun i => i.val-j.val) (fun b => if b.2 then 0 else 2) := by
  rcases e with ⟨i|⟨b,t⟩,h⟩ <;> rfl

/-- Exhibit all valid indices 0 through min(3,d)-1 exactly once for each
junction. Ends, interior junctions and the cases d=1,2,3 share this indexing. -/
def localPorts {d : ℕ} (j : Fin (nodes d)) : {l : Local d // anchor l=j.val} ≃ Fin (min 3 d) where
  toFun := localSlot j
  invFun := atSlot j
  left_inv e := by
    have dj := j.isLt
    have nd : 0<d := by by_contra! z; simp [show d=0 by omega,nodes] at dj
    have form := linear d nd
    rcases e with ⟨i|⟨b,t⟩,h⟩
    · have hi := i.isLt
      change min (i.val-1) (nodes d-1)=j.val at h
      have lo : ¬(i.val-j.val=0 ∧ 0<j.val) := by omega
      have hi' : ¬(i.val-j.val=2 ∧ j.val+1<nodes d) := by omega
      apply Subtype.ext
      simp [atSlot,localSlot_val,lo,hi',Fin.ext_iff]
      omega
    · have hb := b.isLt
      cases t with
      | false =>
        change b.val+0=j.val at h
        have go : j.val+1<nodes d := by omega
        apply Subtype.ext
        simp [atSlot,localSlot_val,go,Fin.ext_iff]
        omega
      | true =>
        change b.val+1=j.val at h
        have go : 0<j.val := by omega
        apply Subtype.ext
        simp [atSlot,localSlot_val,go,Fin.ext_iff]
        omega
  right_inv q := by
    apply Fin.ext
    simp only [localSlot_val,atSlot]
    split_ifs <;> simp_all <;> omega

variable {n : ℕ} (freq : Fin n → ℕ) {C : Type} (cl : Port freq → C)

private def wireOf (v : Fin n) : Local (freq v) → Wire freq
  | .inl i => (.inl ⟨v,i⟩,true)
  | .inr (b,side) => (.inr ⟨v,b⟩,side)

private theorem anchor_lt {d : ℕ} (l : Local d) : anchor l<nodes d := by
  rcases l with i|⟨b,t⟩
  · exact (attachment d i).isLt
  · have := b.isLt; cases t <;> simp [anchor] <;> omega

private theorem row_wireOf (v : Fin n) (l : Local (freq v)) :
    row freq cl (wireOf freq v l)=.inr ⟨v,⟨anchor l,anchor_lt l⟩⟩ := by
  rcases l with i|⟨b,t⟩ <;> rfl

private theorem wireOf_inj (v : Fin n) : Function.Injective (wireOf freq v) := by
  intro a b h
  rcases a with i|⟨edge,t⟩ <;> rcases b with j|⟨k,u⟩ <;> simp_all [wireOf]

private theorem covers_junction (v : Fin n) (j : Fin (nodes (freq v))) (e : Wire freq)
    (h : row freq cl e=.inr ⟨v,j⟩) : ∃ l, wireOf freq v l=e := by
  obtain ⟨l,t⟩ := e
  rcases l with ⟨w,i⟩|⟨w,b⟩
  · cases t with
    | false => cases h
    | true =>
      have same : w=v := congrArg Sigma.fst (Sum.inr.inj h)
      subst w
      exact ⟨.inl i,rfl⟩
  · have same : w=v := congrArg Sigma.fst (Sum.inr.inj h)
    subst w
    exact ⟨.inr (b,t),rfl⟩

theorem junction_arity (v : Fin n) (j : Fin (nodes (freq v))) :
    Fintype.card {e : Wire freq // row freq cl e=.inr ⟨v,j⟩}=min 3 (freq v) := by
  let f (z : {l : Local (freq v) // anchor l=j.val}) :
      {e : Wire freq // row freq cl e=.inr ⟨v,j⟩} :=
    ⟨wireOf freq v z.val,by rw [row_wireOf]; simp [z.property]⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (wireOf_inj freq v (congrArg Subtype.val h))
    · rintro ⟨e,he⟩
      obtain ⟨l,rfl⟩ := covers_junction freq cl v j e he
      rw [row_wireOf] at he
      exact ⟨⟨l,congrArg (fun J : Junction freq => J.2.val) (Sum.inr.inj he)⟩,rfl⟩
  simpa using Fintype.card_congr ((Equiv.ofBijective f bij).symm.trans (localPorts j))

theorem column_arity (b : Segment freq) : Fintype.card {e : Wire freq // e.1=b}=2 := by
  let half : {e : Wire freq // e.1=b} ≃ Bool := {
    toFun := fun e => e.val.2
    invFun := fun s => ⟨(b,s),rfl⟩
    left_inv := by rintro ⟨⟨_,s⟩,rfl⟩; rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr half

end
end ModeCount.CNFChain
