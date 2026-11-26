import ModeCount.Subexponential
import ModeCount.SourceCostTraversal

namespace ModeCount.SourceCost
open Finset Hermite Creation Real Packet RawLayout

/-- Any entry tables on the actual wire/vertex types are allowed for this
cost theorem. The proof uses the precision, group, and endpoints of each
request; tensor values have no effect on full-domain traversal. -/
inductive ChildAt {F ell} {T : Input F ell} (D : Active T) : Address → Input F ell → Prop where
  | created (t ht ha) (index : ℕ) (beta : List ℕ) (g : Fin 64)
      (H : ChildNetwork {e // label (rowGroup T.graph (D.layout t ht ha).groups)
          (columnGroup T.graph (D.layout t ht ha).groups) e = g}
        {v // (D.layout t ht ha).groups v=g} D.P (RingUV F ell)) :
      ChildAt D ⟨t,index,beta,g⟩ (childInput (T.depth+1) (Creation.nodePrecision T.wires D.a D.u T.p t) H)

private theorem childAccess {F ell} {T U : Input F ell} {D : Active T} {x : Address}
    (h : ChildAt D x U) {C s lam} (reach : Reachable C s lam T)
    (ha : D.a=aSched lam T.depth) (hu : D.u=uSched lam T.depth) :
    Reachable C s lam U ∧ U.depth=T.depth+1 := by
  cases h with
  | created t ht ha' index beta g H => exact ⟨.child reach D ha hu t ht ha' g H,rfl⟩

inductive Execution {F ell} (s lam : ℕ) : Input F ell → CallTree → Prop where
  | leaf (T) : Execution s lam T (.node [])
  | active {T : Input F ell} (D : Active T) (atA : D.a=aSched lam T.depth)
      (atU : D.u=uSched lam T.depth) (above : leafLimit s lam<T.wires)
      (cross : ℕ → D.P → Bool) (strong : Bool)
      (next : Address → Input F ell) (tree : Address → CallTree)
      (shape : ∀ x∈addresses D cross strong, ChildAt D x (next x))
      (children : ∀ x∈addresses D cross strong, Execution s lam (next x) (tree x)) :
      Execution s lam T (.node ((addresses D cross strong).map tree))

/-- A completed sequence of callbacks gives the child list in the tree rule
even when different request addresses return identical trees. -/
private theorem gathered_map {ε : Type*} (child : Address → Except ε CallTree)
    {xs : List Address} {ts : List CallTree} (h : gather child xs=.ok ts) :
    ts=xs.map (fun x => (child x).toOption.getD (.node [])) ∧
    ∀ x∈xs, child x=.ok ((child x).toOption.getD (.node [])) := by
  have rel := gather_success h
  clear h
  induction rel with
  | nil => simp
  | @cons x t xs ts head tail ih =>
    obtain ⟨eq,valid⟩ := ih
    refine ⟨by simp [head,eq,Except.toOption],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · simp [head,Except.toOption]
    · exact valid v hv

theorem execution_of_calls {F ell s lam ε} {T : Input F ell} (D : Active T)
    (ha : D.a=aSched lam T.depth) (hu : D.u=uSched lam T.depth)
    (above : leafLimit s lam<T.wires) (cross : ℕ → D.P → Bool) (strong : Bool)
    (next : Address → Input F ell) (child : Address → Except ε CallTree) (ts : List CallTree)
    (done : gather child (addresses D cross strong)=.ok ts)
    (shape : ∀ x∈addresses D cross strong, ChildAt D x (next x))
    (sound : ∀ x∈addresses D cross strong, ∀ t, child x=.ok t → Execution s lam (next x) t) :
    Execution s lam T (.node ts) := by
  obtain ⟨eq,ok⟩ := gathered_map child done
  rw [eq]
  exact .active D ha hu above cross strong next _ shape (fun x hx => sound x hx _ (ok x hx))

private noncomputable def pref (lam : ℕ) : ℕ := 2^(8*lam)
private def levelWires (C s d : ℕ) := C*s/8^d
private noncomputable def branching (C s lam d : ℕ) : ℕ :=
  if uSched lam d=0 then 0 else
    ⌊(pref lam:ℝ)*exp ((2*π*√34)*(levelWires C s d/√(uSched lam d)))⌋₊

private theorem local_branch (C : ℕ) (hc : 1≤C) :
    ∃ cut, ∀ lam ≥ cut, ∀ {F ell s} {T : Input F ell} (D : Active T)
      (cross : ℕ → D.P → Bool) (strong : Bool),
    D.a=aSched lam T.depth → D.u=uSched lam T.depth → Reachable C s lam T →
    0<s → s≤2^lam → leafLimit s lam<T.wires →
    (addresses D cross strong).length ≤ branching C s lam T.depth := by
  obtain ⟨cut,h⟩ := padded_calls_bound C hc
  refine ⟨max (max cut C) 8,?_⟩
  intro lam hl F ell s T D cross strong ha hu reach hs hi above
  have hl8 : 8≤lam := by omega
  have hm := (reachable_bounds reach).1
  have base := h lam (by omega) D cross strong ha hu reach hs (by omega) above
  have hlen : 2^(D.a+1)≤2^(lam+1) :=
    Nat.pow_le_pow_right (by decide) (by have := aSched_le lam T.depth; omega)
  have cap : C≤2^lam := by have := Nat.lt_two_pow_self (n:=lam); omega
  have size : T.wires≤2^(lam+lam) := by
    rw [pow_add]
    exact ((Nat.le_mul_of_pos_right _ (by positivity : 0<8^T.depth)).trans hm).trans (Nat.mul_le_mul cap hi)
  have grid : T.wires*(2^(D.a+1)-1)+1 ≤ 2^(lam+lam+(lam+1)+1) := by
    have b := Nat.mul_le_mul size ((Nat.sub_le _ 1).trans hlen)
    rw [←pow_add] at b
    exact (Nat.succ_le_succ b).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have product : 2^(D.a+1)*(T.wires*(2^(D.a+1)-1)+1)*64 ≤ pref lam := by
    have b := Nat.mul_le_mul_right 64 (Nat.mul_le_mul hlen grid)
    rw [show (64:ℕ)=2^6 by decide,←pow_add,←pow_add] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have wires : T.wires ≤ levelWires C s T.depth :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hm
  have pos : uSched lam T.depth≠0 := by rw [←hu]; exact D.positive.ne'
  rw [addresses_length,branching,ite_eq_right pos,Nat.le_floor_iff (by positivity)]
  refine base.trans ?_
  rw [mul_right_comm _ _ (64:ℝ),hu]
  apply mul_le_mul _ _ (by positivity) (Nat.cast_nonneg _)
  · exact_mod_cast product
  · apply exp_le_exp.mpr
    rw [mul_div_assoc]
    gcongr

theorem execution_calls (C : ℕ) (hc : 1≤C) :
    ∃ cut, ∀ lam ≥ cut, ∀ {F ell s} {T : Input F ell} {tree : CallTree},
    2^(lam-1) ≤ s → s ≤ 2^lam → T.depth = 0 → Reachable C s lam T →
    Execution s lam T tree →
    (tree.size:ℝ) ≤ exp ((2^11*(2*π*√34)*C+1)*s/√(lam:ℝ)) := by
  obtain ⟨cut,localBound⟩ := local_branch C hc
  refine ⟨max cut 64,?_⟩
  intro lam hl F ell s T tree lo hi root reach run
  have hs : 0<s := (Nat.two_pow_pos _).trans_le lo
  let b := branching C s lam
  have branches {U : Input F ell} {v : CallTree} (execution : Execution s lam U v)
      (access : Reachable C s lam U) :
      CallTree.Branch (fun j => b (U.depth+j)) v := by
    induction execution with
    | leaf U => exact .node (Nat.zero_le _) (by simp)
    | @active U D ha hu above cross strong next tree shape children ih =>
      apply CallTree.Branch.node
      · simpa [b] using localBound lam (by omega) D cross strong ha hu access hs hi above
      · intro c hc'
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc'
        obtain ⟨nextReach,depth⟩ := childAccess (shape x hx) access ha hu
        simpa [depth,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih x hx nextReach
  have branch : CallTree.Branch b tree := by simpa [root] using branches run reach
  let top := (lam+1).log2+1
  have stop : uSched lam top=0 := by
    apply Nat.div_eq_of_lt
    have l := (Nat.log2_eq_iff (by omega : lam+1≠0)).mp (rfl : (lam+1).log2=(lam+1).log2)
    dsimp [top]; omega
  have witness : ∃ d, uSched lam d=0 := ⟨top,stop⟩
  let n := Nat.find witness
  have atN : uSched lam n=0 := Nat.find_spec witness
  have upto (d) (hd : d<n) : 0<uSched lam d :=
    Nat.pos_of_ne_zero (Nat.find_min witness hd)
  apply contraction_calls_bound (lam:=lam) (n:=n) (Q:=pref lam)
    (C:=(C:ℝ)) (s:=(s:ℝ)) (κ:=2*π*√34) (by omega) (by positivity) (by positivity)
    tree b (levelWires C s) branch
  · simp [b,branching,atN]
  · intro j hj
    simpa [b,branching,(upto j hj).ne'] using (show 1 ≤
      ⌊(pref lam:ℝ)*exp ((2*π*√34)*(levelWires C s j/√(uSched lam j)))⌋₊ by
      apply (Nat.le_floor_iff (by positivity)).mpr
      have q : 1≤(pref lam:ℝ) := by exact_mod_cast (Nat.two_pow_pos (8*lam))
      have e : 1≤exp ((2*π*√34)*(levelWires C s j/√(uSched lam j))) := by
        apply Real.one_le_exp; positivity
      simpa using mul_le_mul q e (by norm_num) (by positivity))
  · exact upto
  · intro j _; exact_mod_cast (Nat.div_mul_le_self (C*s) (8^j))
  · intro j hj; simp only [b,branching,ite_eq_right (upto j hj).ne']; apply Nat.floor_le; positivity
  · omega
  · have bound : n≤top := Nat.find_min' witness stop
    dsimp [top] at bound; omega
  · rfl
  · rfl
  · exact lo

end ModeCount.SourceCost
