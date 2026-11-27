import ModeCount.PacketPreparation
import ModeCount.HistogramProductCost

namespace ModeCount.PreparationCost
open PacketPreparation Packet.Iterator NativeLeafCost

/-- Follow both scalar_mul branches of Ring.scalar_pow. Halving the exponent
supplies structural fuel. The final iteration omits the unused square. -/
def powerCharge (mulPrice : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n=0 then 0 else
      (if n%2=1 then mulPrice else 0) +
      (if n/2=0 then 0 else mulPrice) + powerCharge mulPrice fuel (n/2)

private theorem power_le (m fuel n : ℕ) : powerCharge m fuel n ≤ fuel*(2*m) := by
  induction fuel generalizing n with
  | zero => simp [powerCharge]
  | succ k ih =>
    have rest := ih (n/2)
    rw [powerCharge,Nat.succ_mul]
    split_ifs <;> omega

/-- After size(n) right shifts the loop exits even if n is a power of two. -/
theorem power_fuel (n : ℕ) : n / 2^n.size = 0 := Nat.div_eq_of_lt (Nat.lt_size_self n)

def binaryPowerCost (m n : ℕ) := powerCharge m n.size n

theorem power_bound (m n : ℕ) : binaryPowerCost m n ≤ n.size*(2*m) := power_le ..

/-- Kernel.value skips the removed root and uses zeta directly at the node.
mulPrice is the charge for one scalar multiply, addPrice for one linear op. -/
def valueCharge (mp ap : ℕ) (t d : ℤ) (roots : List ℤ) :=
  mp + (roots.map (fun s => if s=d then 0 else mp + if s=t then 0 else mp+ap)).sum

def valueBound (mp ap nodes : ℕ) := mp + nodes*(mp+(mp+ap))

private theorem map_sum_bound {α : Type*} (xs : List α) (f : α → ℕ) (cap : ℕ)
    (fits : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (fits _ List.mem_cons_self)
      (ih (fun y hy => fits y (List.mem_cons_of_mem _ hy)))).trans_eq (Nat.add_comm ..)

theorem value_bound (mp ap : ℕ) (t d : ℤ) (rs : List ℤ) :
    valueCharge mp ap t d rs ≤ valueBound mp ap rs.length := by
  apply Nat.add_le_add_left
  apply map_sum_bound
  intro s _
  split_ifs <;> omega

/-- One normalized unit, the fixed-round Newton inverse (including its
postcheck), ratio multiplication, the Cauchy value, binary power and product. -/
def modeCharge (mp ap p : ℕ) (t d : ℤ) (rs : List ℤ) (b : ℕ) :=
  mp+ap + PreparationExpr.rounds p*(2*mp+ap) + mp + mp +
    valueCharge mp ap t d rs + binaryPowerCost mp b + mp

def modeBound (mp ap p nodes exponentBits : ℕ) :=
  mp+ap + PreparationExpr.rounds p*(2*mp+ap) + mp + mp +
    valueBound mp ap nodes + exponentBits*(2*mp) + mp

private theorem mode_bound (mp ap p : ℕ) (t d : ℤ) (rs : List ℤ) (b B : ℕ) (hb : b.size ≤ B) :
    modeCharge mp ap p t d rs b ≤ modeBound mp ap p rs.length B := by
  have v := value_bound mp ap t d rs
  have h := (power_bound mp b).trans (Nat.mul_le_mul_right _ hb)
  unfold modeCharge modeBound
  omega

/-- Scalar arithmetic ledger for each affine row. Both column bits and row
signs follow the executed branches. Integer source moments are a separate stage. -/
def rowCharge (mp ap p : ℕ) (t : ℤ) (rs : List ℤ) (cols : List Port)
    (ms : List Mode) (row : Port) :=
  (cols.map (fun c => if c.2 then valueCharge mp ap t (offset row.1 c.1) rs + ap else 0)).sum +
    (if row.2 then 0 else ap) +
    (ms.map (fun m => modeCharge mp ap p t (offset row.1 m.tile) rs m.exponent +
      if row.2 then 0 else ap)).sum

def rowBound (mp ap p nodes cols targets B : ℕ) :=
  cols*(valueBound mp ap nodes+ap) + ap + targets*(modeBound mp ap p nodes B+ap)

private theorem row_bound (mp ap p : ℕ) (t : ℤ) (rs : List ℤ) (cols : List Port)
    (ms : List Mode) (row : Port) (B : ℕ) (fits : ∀ m ∈ ms, m.exponent.size ≤ B) :
    rowCharge mp ap p t rs cols ms row ≤ rowBound mp ap p rs.length cols.length ms.length B := by
  unfold rowCharge rowBound
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply map_sum_bound
      intro c _
      split
      · exact Nat.add_le_add_right (value_bound ..) _
      · omega
    · split <;> omega
  · apply map_sum_bound
    intro m hm
    exact Nat.add_le_add (mode_bound _ _ _ _ _ _ _ _ (fits m hm)) (by split <;> omega)

/-- The scalar part of the source stage runs to completion before the zero
test. The infeasible branch performs no scalar arithmetic. -/
def setupCharge (mp ap p : ℕ) (t : ℤ) (rs : List ℤ) (rows cols : List Port)
    (target sourced : List Mode) (sourceZero : Bool) :=
  if rows.length < (target.map Mode.power).sum then 0 else
    (sourced.map (fun m => binaryPowerCost mp m.power + mp)).sum +
    if sourceZero then 0 else (rows.map (rowCharge mp ap p t rs cols target)).sum

def setupBound (mp ap p nodes rows cols targets sources B : ℕ) :=
  sources*(B*(2*mp)+mp) + rows*rowBound mp ap p nodes cols targets B

theorem setup_bound (mp ap p : ℕ) (t : ℤ) (rs : List ℤ) (rows cols : List Port)
    (target sourced : List Mode) (sourceZero : Bool) (B : ℕ)
    (ht : ∀ m ∈ target, m.exponent.size ≤ B) (hs : ∀ m ∈ sourced, m.power.size ≤ B) :
    setupCharge mp ap p t rs rows cols target sourced sourceZero ≤
      setupBound mp ap p rs.length rows.length cols.length target.length sourced.length B := by
  unfold setupCharge setupBound
  split
  · omega
  apply Nat.add_le_add
  · apply map_sum_bound
    intro m hm
    exact Nat.add_le_add_right ((power_bound ..).trans (Nat.mul_le_mul_right _ (hs m hm))) _
  · split
    · omega
    · exact map_sum_bound _ _ _ (fun row _ => row_bound _ _ _ _ _ _ _ _ _ ht)

/-- Add an arbitrary operand-sensitive product-loop ledger already certified
for the concrete native multiplier. When the source vanishes the engine skips
both the generator and the finishing product. -/
theorem packet_scalar_cost {rows cols : List Port} {target sourced : List Mode} {ws : List Word}
    (run : PacketTrace rows.length (target.map Mode.power) ws)
    (p e taps : ℕ) (t : ℤ) (rs : List ℤ) (srcZero : Bool) (B : ℕ)
    (ht : ∀ m ∈ target, m.exponent.size ≤ B) (hs : ∀ m ∈ sourced, m.power.size ≤ B)
    (tapsFit : taps ≤ e) (tap : ℕ → ℕ) (table : DigitTable) :
    let mp := scalarBound p e
    let ap := addCharge p e
    setupCharge mp ap p t rs rows cols target sourced srcZero +
      (if rows.length < (target.map Mode.power).sum ∨ srcZero then 0 else
        productLoopCharge p e taps tap table ws + mp) ≤
      setupBound mp ap p rs.length rows.length cols.length target.length sourced.length B +
      ws.length*(rows.length*mp+ap) + mp := by
  dsimp only
  have prep := setup_bound (scalarBound p e) (addCharge p e) p t rs rows cols target sourced srcZero B ht hs
  have prodCost := native_packet_bound run p e taps tapsFit tap table
  split <;> omega

/-- The full signed factorial derivative fits in the bit budget, including
its unreduced value before modular inversion. -/
theorem derivative_width (L : ℕ) (pos : 0<L) :
    (L.factorial*(L-1).factorial).size ≤ 2*L*L.size := by
  have strict : L^L < (2^L.size)^L := Nat.pow_lt_pow_left (Nat.lt_size_self L) (by omega)
  have fac := L.factorial_le_pow.trans_lt strict
  have smaller := Nat.factorial_le (Nat.sub_le L 1)
  have product := Nat.mul_lt_mul_of_lt_of_le fac (smaller.trans fac.le) (by positivity)
  apply Nat.size_le.mpr
  calc
    _ < (2^L.size)^L * (2^L.size)^L := product
    _ = 2^(2*L*L.size) := by rw [←pow_add,←pow_mul]; congr 1; ring

/-- Peak of the coefficient table while constructing row number r, including
the unfinished row. Rows occupy one scalar per targeted mode and a constant. -/
theorem table_prefix_payload (rows r cells targets e p : ℕ)
    (inRows : r < rows) (inRow : cells ≤ targets+1) :
    (r*(targets+1)+cells)*e*p ≤ rows*(targets+1)*e*p := by
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  calc
    _ ≤ r*(targets+1)+(targets+1) := Nat.add_le_add_left inRow _
    _ = (r+1)*(targets+1) := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ inRows

/-- The same binary loop is used with scalar multiplication and with masked
integer multiplication. No recursive call occurs after the last exponent bit. -/
def powerLoop {α : Type*} (op : α → α → α) : ℕ → ℕ → α → α → α
  | 0, _, _, acc => acc
  | fuel+1, n, base, acc =>
    if n=0 then acc else
      let acc' := if n%2=1 then op acc base else acc
      if n/2=0 then acc' else powerLoop op fuel (n/2) (op base base) acc'

private theorem power_digits {A : Type*} [CommMonoid A] (a : A) (n : ℕ) :
    a^n = (if n%2=1 then a else 1)*(a*a)^(n/2) := by
  calc
    _ = a^(n%2+2*(n/2)) := congrArg _ (Nat.mod_add_div n 2).symm
    _ = _ := by
      rw [pow_add,pow_mul,pow_two]
      have := Nat.mod_lt n (by decide : 0<2)
      rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp [h]

theorem power_loop_value {α A : Type*} [CommMonoid A] (op : α → α → α) (f : α → A)
    (mult : ∀ a b, f (op a b) = f a*f b) (fuel n : ℕ) (fits : n < 2^fuel) (a acc : α) :
    f (powerLoop op fuel n a acc) = f acc * (f a)^n := by
  induction fuel generalizing n a acc with
  | zero =>
    have hn : n=0 := by simpa using fits
    simp [powerLoop,hn]
  | succ k ih =>
    rw [pow_succ] at fits
    have half : n/2 < 2^k := by omega
    rw [powerLoop]
    split
    next hn => simp [hn]
    next =>
      dsimp only
      rw [power_digits (f a) n]
      split
      next done => by_cases odd : n%2=1 <;> simp [done,odd,mult]
      next =>
        rw [ih _ half,mult]
        by_cases odd : n%2=1 <;> simp [odd,mult,mul_assoc]

/-- Masked positive power used by source_moment for every matching column.
A zero assignment bit still incurs this work. -/
def maskedPower (p base n : ℕ) :=
  let mask := 2^p-1
  powerLoop (fun x y => (x*y) &&& mask) n.size n (base &&& mask) (1 &&& mask)

theorem masked_power_exact (p base n : ℕ) :
    maskedPower p base n = base^n % 2^p := by
  let m := 2^p
  let op := fun x y : ℕ => (x*y) &&& (2^p-1)
  have mult (x y : ℕ) : ((op x y : ℕ) : ZMod m) = (x : ZMod m)*y := by
    simp [op,m,Nat.and_two_pow_sub_one_eq_mod]
  have eq := power_loop_value op (fun x : ℕ => (x : ZMod m)) mult n.size n
    (Nat.lt_size_self n) (base &&& (2^p-1)) (1 &&& (2^p-1))
  have bounded (fuel n a acc : ℕ) (ha : a < m) (hc : acc < m) :
      powerLoop op fuel n a acc < m := by
    induction fuel generalizing n a acc with
    | zero => exact hc
    | succ k ih =>
      have prod (x y : ℕ) : op x y < m := by
        simpa [op,m,Nat.and_two_pow_sub_one_eq_mod] using Nat.mod_lt (x*y) (Nat.two_pow_pos p)
      rw [powerLoop]
      split
      · exact hc
      · dsimp only
        have acc' : (if n%2=1 then op acc a else acc) < m := by split <;> first | exact hc | apply prod
        split
        · exact acc'
        · exact ih _ _ _ (prod ..) acc'
  have bound : maskedPower p base n < m := by
    apply bounded
    all_goals rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have equality : (maskedPower p base n : ZMod m) = (base:ZMod m)^n := by
    simpa [maskedPower,op,m,Nat.and_two_pow_sub_one_eq_mod] using eq
  rw [← Nat.cast_pow] at equality
  have hv := congrArg ZMod.val equality
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt bound] using hv

/-- Cost of the integer part of a source moment. A word tariff charges a
slot test even on mismatch and the offset, mask and accumulation on a hit.
Each multiplication in the binary loop is followed by masking. -/
def momentCharge (wordPrice mulMaskPrice tile stride b : ℕ) (cols : List Port) :=
  wordPrice + (cols.map fun c => wordPrice +
    if c.1%stride=tile then wordPrice + binaryPowerCost mulMaskPrice b else 0).sum

def momentBound (wordPrice mulMaskPrice cols exponentBits : ℕ) :=
  wordPrice + cols*(wordPrice+(wordPrice+exponentBits*(2*mulMaskPrice)))

theorem moment_bound (wordPrice mulMaskPrice tile stride b B : ℕ)
    (fits : b.size ≤ B) (cols : List Port) :
    momentCharge wordPrice mulMaskPrice tile stride b cols ≤
      momentBound wordPrice mulMaskPrice cols.length B := by
  apply Nat.add_le_add_left
  apply map_sum_bound
  intro c _
  have cost := (power_bound mulMaskPrice b).trans (Nat.mul_le_mul_right _ fits)
  split <;> omega

/-- Bound the unreduced wide product of two canonical base residues. -/
theorem masked_product_width (p x y : ℕ) (hx : x < 2^p) (hy : y < 2^p) :
    (x*y).size ≤ 2*p := by
  apply Nat.size_le.mpr
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le hx hy.le (Nat.two_pow_pos _)

/-- Replacing the modular-power primitive in the port fold preserves the
creation-word calculation, including zero bits and repeated port occurrences. -/
def maskedMoment (tile stride b p : ℕ) : List Port → ℕ → ℕ
  | [], v => v
  | c :: cs, v => maskedMoment tile stride b p cs (if c.1%stride=tile then
      (v+maskedPower p ((c.1-tile)/stride) b*c.2.toNat) &&& (2^p-1) else v)

theorem masked_moment_eq (tile stride b p : ℕ) (cols : List Port) (v : ℕ) :
    maskedMoment tile stride b p cols v = SourceMoment.loop tile stride b p cols v := by
  induction cols generalizing v with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨slot,bit⟩ := c
    simp only [maskedMoment,SourceMoment.loop,masked_power_exact,ih]

/-- Arithmetic, mode-index inspection, and histogram digit traversal in one
ledger. Tariffs are per index and bounded-word operation. The price of a
masked product is anchored to its two p-bit operands. -/
def work (p e taps : ℕ) (tap : ℕ → ℕ) (table : DigitTable)
    (indices indexPrice wordPrice : ℕ) (t : ℤ) (rs : List ℤ)
    (rows cols : List Port) (target sourced : List Mode) (stride : ℕ)
    (srcZero : Bool) (ws : List Word) :=
  let mp := scalarBound p e
  let ap := addCharge p e
  (indices+1)*indexPrice + setupCharge mp ap p t rs rows cols target sourced srcZero +
  (if rows.length < (target.map Mode.power).sum then 0 else
    (sourced.map fun m => momentCharge wordPrice (4*(2*p+1)^2) m.tile stride m.exponent cols).sum) +
  (if rows.length < (target.map Mode.power).sum ∨ srcZero then 0 else
    productLoopCharge p e taps tap table ws + mp + (ws.map wordWork).sum*indexPrice)

def fixedWork (p e nodes r c targets sources bits indices indexPrice wordPrice : ℕ) :=
  (indices+1)*indexPrice + setupBound (scalarBound p e) (addCharge p e) p nodes r c targets sources bits +
  sources*momentBound wordPrice (4*(2*p+1)^2) c bits + scalarBound p e

def perWord (p e r indexPrice : ℕ) := r*scalarBound p e+addCharge p e+(5*r+2)*indexPrice

theorem work_bound {rows cols : List Port} {target sourced : List Mode} {ws : List Word}
    (run : PacketTrace rows.length (target.map Mode.power) ws)
    (p e taps : ℕ) (tap : ℕ → ℕ) (table : DigitTable) (indices ip wp : ℕ)
    (t : ℤ) (rs : List ℤ) (stride : ℕ) (zero : Bool) (B : ℕ)
    (ht : ∀ m ∈ target, m.exponent.size ≤ B)
    (hs : ∀ m ∈ sourced, m.power.size ≤ B ∧ m.exponent.size ≤ B) (htaps : taps ≤ e) :
    work p e taps tap table indices ip wp t rs rows cols target sourced stride zero ws ≤
      fixedWork p e rs.length rows.length cols.length target.length sourced.length B indices ip wp +
      ws.length*perWord p e rows.length ip := by
  have setup := setup_bound (scalarBound p e) (addCharge p e) p t rs rows cols target sourced zero B ht
    (fun m hm => (hs m hm).1)
  have moments := map_sum_bound sourced
    (fun m => momentCharge wp (4*(2*p+1)^2) m.tile stride m.exponent cols)
    (momentBound wp (4*(2*p+1)^2) cols.length B) (fun m hm => moment_bound _ _ _ _ _ _ (hs m hm).2 _)
  have prodCost := native_packet_bound run p e taps htaps tap table
  have digits := Nat.mul_le_mul_right ip (packet_work_bound run)
  unfold work fixedWork perWord
  dsimp only
  rw [Nat.mul_add ws.length,←Nat.mul_assoc ws.length (5*rows.length+2) ip]
  split_ifs <;> omega

/-- The schedule applies to the emitted histogram, after paying the fixed
setup cost once, even when the histogram is empty. -/
theorem scheduled_work {rows cols : List Port} {target sourced : List Mode} {ws : List Word}
    (run : PacketTrace rows.length (target.map Mode.power) ws)
    (p e taps : ℕ) (tap : ℕ → ℕ) (table : DigitTable) (indices ip wp : ℕ)
    (t : ℤ) (rs : List ℤ) (stride : ℕ) (zero : Bool) (B : ℕ)
    (ht : ∀ m ∈ target, m.exponent.size ≤ B)
    (hs : ∀ m ∈ sourced, m.power.size ≤ B ∧ m.exponent.size ≤ B) (htaps : taps ≤ e)
    {s lam depth : ℕ} (hl : 64 ≤ lam) (low : 2^(lam-1) ≤ s) (high : s ≤ 2^lam)
    (widthFits : rows.length ≤ 2^aSched lam depth) :
    (work p e taps tap table indices ip wp t rs rows cols target sourced stride zero ws : ℝ) ≤
      (fixedWork p e rs.length rows.length cols.length target.length sourced.length B indices ip wp : ℝ) +
      Real.exp ((s:ℝ)/Real.sqrt lam)*(perWord p e rows.length ip : ℝ) := by
  have bound := work_bound (cols:=cols) run p e taps tap table indices ip wp t rs stride zero B ht hs htaps
  have realBound := (Nat.cast_le (α:=ℝ)).mpr bound
  push_cast at realBound
  exact realBound.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (scheduled_visit_count run hl low high widthFits) (Nat.cast_nonneg _)) _)

/-- Peak resident table payload while rows are appended sequentially. The
scratch allowance is reused at each coefficient. Empty rows lists allocate
no coefficient scratch. The output list for one row is shared with the table. -/
def buildPeak {A : Type*} (e p scratch : ℕ) : List (List A) → ℕ → ℕ
  | [], live => live
  | row :: tail, live =>
    let complete := live+row.length*e*p
    max (complete+scratch) (buildPeak e p scratch tail complete)

theorem affine_build_peak {A : Type*} [CommRing A] (q : Point A) (rows cols : List Port)
    (target : List Mode) (e scratch live : ℕ) :
    buildPeak e q.p scratch (rows.map (makeRow q cols target)) live ≤
      live + rows.length*(target.length+1)*e*q.p + scratch := by
  induction rows generalizing live with
  | nil => simp [buildPeak]
  | cons row rows ih =>
    simp only [List.map_cons,buildPeak,List.length_cons,Nat.succ_mul]
    have len : (makeRow q cols target row).length = target.length+1 := by simp [makeRow]
    rw [len]
    have total : live+(target.length+1)*e*q.p+rows.length*(target.length+1)*e*q.p+scratch =
        live+(rows.length*(target.length+1)+(target.length+1))*e*q.p+scratch := by ring
    apply max_le
    · exact (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans_eq total
    · exact (ih _).trans_eq total

/-- Polynomial table payload throughout construction under the same positive
power and feasibility guards as the allocation. Scalar scratch is explicit
so callers can compose the bound with their chosen arithmetic implementation. -/
theorem feasible_build_peak {A : Type*} [CommRing A] (q : Point A) (rows cols : List Port)
    (target : List Mode) (e scratch : ℕ)
    (positive : ∀ m ∈ target, 0 < m.power) (fits : (target.map Mode.power).sum ≤ rows.length) :
    buildPeak e q.p scratch (rows.map (makeRow q cols target)) 0 ≤
      e*rows.length*(rows.length+1)*q.p + scratch := by
  have payload := affine_table_payload rows.length e q.p (target.map Mode.power)
    (by intro n hn; obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn; exact positive m hm) fits
  have h := affine_build_peak q rows cols target e scratch 0
  simp only [Nat.zero_add] at h
  simp only [List.length_map] at payload
  apply h.trans (Nat.add_le_add_right _ _)
  convert payload using 1 <;> ring

end ModeCount.PreparationCost
