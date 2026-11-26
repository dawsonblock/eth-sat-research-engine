import ModeCount.ReturnedChildRun

namespace ModeCount.ReturnedRecovery
open Creation ReturnedNetwork RawLayout Packet PacketOrdinal Hermite Polynomial Finset PythonOdometer
open scoped Polynomial Classical

noncomputable section
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {m a : ℕ}
    (N : Parent R C m) (i : Fin a)
    {F : twoIntegral[X]} {ell : ℕ} (hf : F.Monic)
    (plan : (U : Input F ell) → Option (Active U))
    (tensor : R ⊕ C → List Bool → RingUV F ell)

local notation "d" => packed N.ends N.labelOrder i
local notation "grp" => label (DirectedLayout.Layout.row d) (DirectedLayout.Layout.col d)
local notation "red(" p ")" => reduceUV (reduceScalar p) F ell

def weight (y x : Fin m → Bool) : RingUV F ell :=
  ∏ v, tensor v ((N.ports v).map ((Sum.elim y x) ∘ Parent.sideWire v))

private def groupFactor (g : Fin 64) (bits : Bits grp g) : RingUV F ell :=
  oldProduct grp (N.vertex i) (fun g v ys => tensor v.val ((N.inherited i g v).map ys)) g bits

theorem parent_weight (y x : Fin m → Bool) :
    ∏ g, groupFactor N i tensor g (groupBits grp (Sum.elim y x) g) = weight N tensor y x := by
  unfold weight
  rw [←Fintype.prod_fiberwise (N.group i) (fun v => tensor v ((N.ports v).map ((Sum.elim y x) ∘ Parent.sideWire v)))]
  apply prod_congr rfl
  intro g _
  unfold groupFactor oldProduct
  apply prod_congr rfl
  intro v _
  apply congrArg (tensor v.val)
  change ((N.inherited i g v).map (fun e => Sum.elim y x e.val.val)) = _
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map (Sum.elim y x)) (N.inherited_order i g v)

def point (depth : ℕ) (j : ℤ) (p w : ℕ) (hw : 0<w) (z : Working F ell p) : Working F ell p :=
  let q := (eval₂RingHom red(p) z).comp (mapRingHom (scalarUV F ell))
  match SourcePointRun.runPoint (List.finRange _) (List.finRange 64)
      (fun b g => Except.ok (ε:=Empty) (ReturnedChildRun.callback N i hf plan tensor depth j p w hw
        (q X) (q (Polynomial.C (oddInverse (a+1) (2^a)))) b g)) with
  | .ok out => out.value
  | .error impossible => nomatch impossible

def slot (base : Fin a) (e : Fin m) : Fin (2^a) :=
  ⟨returnedSlot N.ends N.labelOrder a e,by rw [returnedSlot_eq N.ends N.labelOrder base]; exact packed_within ..⟩

private theorem signed_grid (a : ℕ) : (range (2^(a+1))).image (signedNode (2^a)) =
    Ico (-(2:ℤ)^a) (2^a) := by
  ext z
  simp only [mem_image,mem_range,mem_Ico,signedNode,pow_succ]
  constructor
  · rintro ⟨n,hn,rfl⟩
    have lim : (n:ℤ)<(2:ℤ)^a*2 := by exact_mod_cast hn
    push_cast; omega
  · rintro ⟨lo,hi⟩
    refine ⟨(z+(2:ℤ)^a).toNat,?_,?_⟩
    · have lim : (z+(2:ℤ)^a).toNat < ((2:ℤ)^a*2).toNat := by omega
      exact_mod_cast lim
    · push_cast; omega

theorem point_eval (base : Fin a) (depth n : ℕ) (j : ℤ)
    (node : signedNode (2^a) n=(2:ℤ)^i.val*(2*j+1)) (p w : ℕ) (hw : 0<w)
    (bound : w≤a+1-i.val) (z : Working F ell p) :
    point N i hf plan tensor depth j p w hw z =
    ((rawPolynomial a n (packed N.ends N.labelOrder base).packet (slot N base)
      (weight N tensor)).map red(p)).eval z := by
  let q := (eval₂RingHom red(p) z).comp (mapRingHom (scalarUV F ell))
  have nilpotent : (2:Working F ell p)^p=0 := by
    exact working_nil ..
  unfold point
  dsimp only
  rw [ReturnedChildRun.complete_point N i hf plan tensor depth j p w hw (q X)
    (q (Polynomial.C (oddInverse (a+1) (2^a)))) bound nilpotent]
  rw [←eval₂_eq_eval_map]
  change _ = (eval₂RingHom red(p) z) _
  have same : weight N tensor = fun y x => ∏ g, groupFactor N i tensor g (groupBits grp (Sum.elim y x) g) :=
    funext fun y => funext fun x => (parent_weight N i tensor y x).symm
  have pkt : (packed N.ends N.labelOrder base).packet = (d).packet := rfl
  rw [same,pkt,raw_eval_point red(p) z a n (d).row (d).col (d).packet (slot N base) (groupFactor N i tensor),
    signed_grid,node]
  have sl : (fun e => (slot N base e).val) = (d).slot := funext fun e => returnedSlot_eq N.ends N.labelOrder i e
  rw [sl]
  unfold ReturnedSlotPoint.parentValue
  apply congrArg (fun old => rawPoint (d).row (d).col (d).packet (d).slot old _ _ _ _ _)
  funext g bits
  exact (map_prod red(p) _ _).symm

theorem node_polynomial (base : Fin a) (depth n : ℕ) (j : ℤ)
    (node : signedNode (2^a) n=(2:ℤ)^i.val*(2*j+1)) (p w : ℕ) (hw : 0<w)
    (bound : w≤a+1-i.val) [Nontrivial (Working F ell p)] (xs : List (Working F ell p))
    (units : xs.Pairwise (fun x y => IsUnit (x-y))) (capacity : m*(2^(a+1)-1)<xs.length) :
    NewtonArrays.interpolate (point N i hf plan tensor depth j p w hw) xs =
      (rawPolynomial a n (packed N.ends N.labelOrder base).packet (slot N base) (weight N tensor)).map red(p) := by
  rw [NewtonArrays.interpolate_eq]
  apply PointInterpolation.newton_exact
  · exact List.pairwise_reverse.mpr (units.imp (fun h => by simpa only [neg_sub] using h.neg))
  · intro z _; exact point_eval N i hf plan tensor base depth n j node p w hw bound z
  · apply degree_le_natDegree.trans_lt
    have lim := (raw_degree a n (packed N.ends N.labelOrder base).packet (slot N base) (weight N tensor))
    simp only [Fintype.card_fin] at lim
    exact_mod_cast (natDegree_map_le.trans_lt (lim.trans_lt (by simpa using capacity)) :
      ((rawPolynomial a n (packed N.ends N.labelOrder base).packet (slot N base) (weight N tensor)).map red(p)).natDegree < xs.reverse.length)
end
end ModeCount.ReturnedRecovery
