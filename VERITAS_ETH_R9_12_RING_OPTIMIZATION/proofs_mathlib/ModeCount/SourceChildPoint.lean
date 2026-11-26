import ModeCount.SourceChildContraction
import ModeCount.SourceChildIncidence
import ModeCount.OrderedPoint

namespace ModeCount.SourceChild
open RawLayout Packet DirectedLayout.Layout
open scoped Classical

/-- Use the source's actual retained-wire and inherited-vertex orders at
every tuple and group. Packet vertices have type Fin q, including all padded
positions. The callback entries are those of the formal local packet. -/
theorem numbered_point {E V A : Type*} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
    [CommRing A] {q r a : ℕ} (d : DirectedLayout.Layout E (Fin q) (Fin r))
    (edges : List E) (en : edges.Nodup) (ea : ∀ e, e ∈ edges)
    (vertices : List V) (vn : vertices.Nodup) (va : ∀ v, v ∈ vertices) (groups : V → Fin r)
    (vertex : ∀ g, {e // label d.row d.col e=g} → {v // groups v=g})
    (entry : ∀ g v, ({e // vertex g e=v} → Bool) → A)
    (hi : d.i<a) (within : ∀ e, d.slot e<2^a) (j : ℤ) (p w : ℕ)
    (hw : 0<w) (bound : w≤a+1-d.i) (nilpotent : (2:A)^p=0) (z invOdd : A) :
    let S := Finset.Ico (-(2:ℤ)^a) (2^a)
    let t := 2^d.i*(2*j+1)
    accumulate (fun pos g =>
      (reindex (d.paddedChild vertex entry S (a+1) p w t z invOdd
          ((d.positions p w hw).symm pos).val g)
        (wireOrder edges en ea (label d.row d.col) g)
        (vertexOrder vertices vn va groups g)).contract) =
      rawPoint d.row d.col d.packet d.slot (oldProduct (label d.row d.col) vertex entry)
        S (a+1) t z invOdd := by
  dsimp only
  simp_rw [reindex_contract]
  exact d.ordered_point vertex entry hi within j p w hw bound nilpotent z invOdd

end ModeCount.SourceChild
