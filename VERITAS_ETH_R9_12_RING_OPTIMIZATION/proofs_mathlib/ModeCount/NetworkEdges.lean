import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

namespace ModeCount.NetworkEdges

/-- Writes to ends[side] in Network.edges, projected onto one side.
The vertex list is in source order; port IDs have already passed their range check. -/
def writes {V : Type*} {m : ℕ} (vs : List V) (ports : V → List (Fin m)) :=
  vs.flatMap fun v => (ports v).map fun e => (e,v)

theorem write_iff {V : Type*} {m : ℕ} (vs : List V) (ports : V → List (Fin m)) (e : Fin m) (v : V) :
    (e,v) ∈ writes vs ports ↔ v∈vs ∧ e∈ports v := by
  simp [writes]

/-- Lookup after a sequence of dictionary writes. The last write wins. -/
def read {V : Type*} {m : ℕ} (ws : List (Fin m × V)) (e : Fin m) : Option V :=
  ws.foldl (fun value pair => if pair.1=e then some pair.2 else value) none

private theorem missed {V : Type*} {m : ℕ} (e : Fin m) (v : Option V) (ws : List (Fin m × V))
    (miss : e ∉ ws.map Prod.fst) :
    ws.foldl (fun value pair => if pair.1=e then some pair.2 else value) v = v := by
  induction ws generalizing v with
  | nil => rfl
  | cons x ws ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    simp [Ne.symm miss.1,ih _ miss.2]

theorem read_owner {V : Type*} {m : ℕ} (ws : List (Fin m × V)) (e : Fin m) (v : V)
    (nd : (ws.map Prod.fst).Nodup) (present : (e,v)∈ws) : read ws e = some v := by
  induction ws with
  | nil => simp at present
  | cons x ws ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp present with same | later
    · subst x
      simp [read,missed e _ ws nd.1]
    · have elsewhere : e ∈ ws.map Prod.fst := List.mem_map.mpr ⟨(e,v),later,rfl⟩
      have other : x.1 ≠ e := fun eq => nd.1 (eq ▸ elsewhere)
      simpa [read,other] using ih nd.2 later

private theorem width {V : Type*} {m : ℕ} (ws : List (Fin m × V)) (nd : (ws.map Prod.fst).Nodup) :
    ws.length ≤ m := by
  simpa [List.toFinset_card_of_nodup nd] using Finset.card_le_univ (ws.map Prod.fst).toFinset

private theorem covers {V : Type*} {m : ℕ} (ws : List (Fin m × V)) (nd : (ws.map Prod.fst).Nodup)
    (size : m ≤ ws.length) (e : Fin m) : ∃ v, (e,v) ∈ ws := by
  have full : (ws.map Prod.fst).toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [List.toFinset_card_of_nodup nd] using size
  have mem : e ∈ (ws.map Prod.fst).toFinset := full ▸ Finset.mem_univ _
  obtain ⟨⟨_,v⟩,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact ⟨v,hv⟩

/-- The source checks that no tagged wire is written twice and that the total
owner count is 2m. Derive both lookup witnesses, including when m=0. -/
theorem validated_ends {R C : Type*} {m : ℕ} (rs : List (Fin m × R)) (cs : List (Fin m × C))
    (rn : (rs.map Prod.fst).Nodup) (cn : (cs.map Prod.fst).Nodup) (total : rs.length+cs.length=2*m)
    (e : Fin m) : (∃ r, read rs e=some r) ∧ (∃ c, read cs e=some c) := by
  have rwid := width rs rn
  have cwid := width cs cn
  obtain ⟨r,hr⟩ := covers rs rn (by omega) e
  obtain ⟨c,hc⟩ := covers cs cn (by omega) e
  exact ⟨⟨r, read_owner rs e r rn hr⟩,⟨c, read_owner cs e c cn hc⟩⟩

/-- Total pair returned in the wire's exact ordinal position. Every lookup is
witnessed by the validator cardinality check. No default vertex is introduced. -/
def endpoints {R C : Type*} {m : ℕ} (rs : List (Fin m × R)) (cs : List (Fin m × C))
    (rn : (rs.map Prod.fst).Nodup) (cn : (cs.map Prod.fst).Nodup) (total : rs.length+cs.length=2*m)
    (e : Fin m) : R × C :=
  let ok := validated_ends rs cs rn cn total e
  ((read rs e).get (by obtain ⟨v,h⟩ := ok.1; rw [h]; rfl),
   (read cs e).get (by obtain ⟨v,h⟩ := ok.2; rw [h]; rfl))

theorem endpoints_at {R C : Type*} {m : ℕ} (rs : List (Fin m × R)) (cs : List (Fin m × C))
    (rn : (rs.map Prod.fst).Nodup) (cn : (cs.map Prod.fst).Nodup) (total : rs.length+cs.length=2*m)
    (e : Fin m) (r : R) (c : C) (hr : (e,r)∈rs) (hc : (e,c)∈cs) :
    endpoints rs cs rn cn total e = (r,c) := by
  simp [endpoints,read_owner rs e r rn hr,read_owner cs e c cn hc]

end ModeCount.NetworkEdges
