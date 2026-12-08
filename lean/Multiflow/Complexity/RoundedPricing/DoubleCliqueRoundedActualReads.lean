import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits

/-! The original pricing loop selects the first sufficiently heavy column with
positive projection. Record the rows inspected, including unsuccessful ones.
Bound the integer products used to compare fractions and to add the partial
sums of their projections, before cancellation to lowest terms. -/
namespace Multiflow.DoubleClique.RoundedActualReads

open CapacityRays RawPriceProgress RawPriceLoop OptimizedPricing
open ProjectionInputBits ProjectionSearchBits ProjectionQueryBits InputPolynomial
open Multiflow.AlgorithmArithmeticCG (Fits)
open private findWithWork dotWithWork dot_spec
  from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private RawProjectionBits.natFits from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {n m : ℕ} {G : Network n m}

/-- The candidate passing both tests is the last inspected row. If no row
passes, the scan reads the whole table. -/
def tested (u : Fin G.nE → ℚ) (T : ℚ) : Pool G → Pool G
  | [] => []
  | z :: zs => if T < z.2 ∧ 0 < projection u z.1 then [z] else z :: tested u T zs

theorem tested_eq (u : Fin G.nE → ℚ) (T : ℚ) (rows : Pool G) :
    tested u T rows =
      rows.takeWhile (fun z => !decide (T < z.2 ∧ 0 < projection u z.1)) ++
        (select u T rows).toList := by
  induction rows with
  | nil => simp [tested,select]
  | cons z zs ih =>
    by_cases hit : T < z.2 ∧ 0 < projection u z.1
    · simp [tested,select,List.find?_cons,hit]
    · have skip : (!decide (T < z.2 ∧ 0 < projection u z.1)) = true := by simp [hit]
      rw [List.takeWhile_cons_of_pos (p:=fun r : Ray G × ℚ => !decide (T < r.2 ∧ 0 < projection u r.1)) skip]
      simpa [tested,select,List.find?_cons,hit] using congrArg (List.cons z) ih

/-- The observed prefix gives the same answer as the executable search. Its
per-row charges sum to the cost of the metered scan, even on a miss. -/
theorem tested_spec (u : Fin G.nE → ℚ) (T : ℚ) (rows : Pool G) :
    select u T (tested u T rows) = select u T rows ∧
    (findWithWork u T rows).2 = ((tested u T rows).map (fun z => (dotWithWork u z.1).2 + 2)).sum ∧
    ∀ z ∈ tested u T rows, z ∈ rows := by
  induction rows with
  | nil => simp [tested, select, findWithWork]
  | cons z zs ih =>
    by_cases hit : T < z.2 ∧ 0 < projection u z.1
    · simp [tested, select, List.find?_cons, findWithWork, (dot_spec u z.1).1, hit]
    · refine ⟨?_, ?_, ?_⟩
      · simpa [tested, select, List.find?_cons, hit] using ih.1
      · simp [tested, findWithWork, (dot_spec u z.1).1, hit, ih.2.1]
      · intro x mem
        rw [tested, if_neg hit] at mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2.2 _ rest)

open private ask step Outcome Outcome.done Outcome.add from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop

private theorem ask_value {H : ℕ} (reply : ∀ b : Fin G.nE → ℕ, Reply G b H) (b : Fin G.nE → ℕ)
    (legal : ∀ e,b e ≤ limit G.nE H) : ask (fun b _ => reply b) b legal = reply b := by
  have transported {x y : Fin G.nE → ℕ} (same : x=y) : (same ▸ reply x : Reply G y H) = reply y := by
    cases same; rfl
  exact transported _

private def nextRay {c : Fin G.nE → ℕ} {rs : List (Ray G)} : Outcome c rs → Option (Ray G)
  | .done .. => none
  | .add r .. => some r

/-- The reported row decides which column the actual price loop adds.
A zero direction terminates the loop and inspects no candidate. -/
def observedChoice {c : Fin G.nE → ℕ} {rs : List (Ray G)} (H : ℕ)
    (reply : ∀ b : Fin G.nE → ℕ, Reply G b H) : Direction G c rs → Option (Ray G)
  | .zero .. => none
  | .move old _ u _ _ _ _ _ _ =>
    let b := fun e => (query old u H e).1
    let a := reply b
    let T : ℚ := threshold G.nE
    (select u T (tested u T (pool b a.den a.paths))).map Prod.fst

theorem observedChoice_step (c : Fin G.nE → ℕ) (H : ℕ) (rs : List (Ray G))
    (kept : Kept c rs) (len : rs.length ≤ G.nE) (dir : Direction G c rs)
    (reply : ∀ b : Fin G.nE → ℕ, Reply G b H) :
    nextRay (step c H rs kept len dir (fun b _ => reply b)) = observedChoice H reply dir := by
  cases dir with
  | zero => rfl
  | move old same u scale pos dec orth unit norm =>
    let b := fun e => (query old u H e).1
    let a := reply b
    obtain ⟨z,_,hit,_⟩ := physical_progress c old H a.den u scale pos dec orth unit norm
      (fun f hf z hz => kept f hf z.1 (same ▸ List.mem_map_of_mem hz))
      a.paths a.count a.valid ⟨a.label,a.gap⟩
    rw [step]
    simp only [ask_value,observedChoice,(tested_spec ..).1]
    split
    · rename_i miss
      simp only [ask_value] at miss
      exact Option.noConfusion (miss.symm.trans hit)
    · rename_i picked found
      simp only [ask_value] at found
      change some picked.1 = _
      exact (congrArg (Option.map Prod.fst) found).symm

/-- The unreduced cross-products used in comparisons and addition, together
with the contracted products when rational arithmetic first divides by a
common factor. The divisors may be the gcds chosen by `Rat.add` and
`Rat.mul`. -/
structure IntegerProducts (W : ℕ) (x y : ℚ) : Prop where
  left : (x.num.natAbs * y.den).size ≤ W
  right : (y.num.natAbs * x.den).size ≤ W
  denominator : (x.den * y.den).size ≤ W
  numeratorProduct : (x.num.natAbs * y.num.natAbs).size ≤ W
  numeratorSum : (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs.size ≤ W
  addAfterDivision : ∀ g : ℕ,
    ((x.den/g)*y.den).size ≤ W ∧
      (x.num * ((y.den/g : ℕ) : ℤ) + y.num * ((x.den/g : ℕ) : ℤ)).natAbs.size ≤ W
  mulAfterDivision : ∀ g₁ g₂ : ℕ,
    ((x.num.tdiv g₁) * (y.num.tdiv g₂)).natAbs.size ≤ W ∧
      ((x.den/g₂)*(y.den/g₁)).size ≤ W

private theorem integer_products {x y : ℚ} {B W : ℕ} (hx : Fits B x) (hy : Fits B y)
    (room : B+B+2 ≤ W) : IntegerProducts W x y := by
  have xn : x.num.natAbs ≤ 2^B := by exact_mod_cast (Int.natCast_natAbs x.num).le.trans hx.1
  have yn : y.num.natAbs ≤ 2^B := by exact_mod_cast (Int.natCast_natAbs y.num).le.trans hy.1
  have prod {a b : ℕ} (ha : a ≤ 2^B) (hb : b ≤ 2^B) : a*b ≤ 2^(B+B) :=
    (Nat.mul_le_mul ha hb).trans_eq (pow_add ..).symm
  have size {a : ℕ} (h : a ≤ 2^(B+B)) : a.size ≤ W :=
    ((Nat.size_le_size h).trans_eq Nat.size_pow).trans (by omega)
  have sumBound {a b : ℤ} (ha : a.natAbs ≤ 2^(B+B)) (hb : b.natAbs ≤ 2^(B+B)) :
      (a+b).natAbs.size ≤ W := by
    have bound : (a+b).natAbs ≤ 2^(B+B+1) := by
      rw [pow_succ]
      exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add ha hb).trans_eq (by omega))
    exact ((Nat.size_le_size bound).trans_eq Nat.size_pow).trans (by omega)
  refine ⟨size (prod xn hy.2), size (prod yn hx.2), size (prod hx.2 hy.2), size (prod xn yn), ?_, ?_, ?_⟩
  · apply sumBound <;> simp only [Int.natAbs_mul, Int.natAbs_natCast]
    · exact prod xn hy.2
    · exact prod yn hx.2
  · intro g
    have xd := (Nat.div_le_self x.den g).trans hx.2
    have yd := (Nat.div_le_self y.den g).trans hy.2
    refine ⟨size (prod xd hy.2), ?_⟩
    apply sumBound <;> simp only [Int.natAbs_mul, Int.natAbs_natCast]
    · exact prod xn yd
    · exact prod yn xd
  · intro g₁ g₂
    simp only [Int.natAbs_mul, Int.natAbs_tdiv, Int.natAbs_natCast]
    exact ⟨size (prod ((Nat.div_le_self _ _).trans xn) ((Nat.div_le_self _ _).trans yn)),
      size (prod ((Nat.div_le_self _ _).trans hx.2) ((Nat.div_le_self _ _).trans hy.2))⟩

def partialProjection (u : Fin G.nE → ℚ) (r : Ray G) (s : Finset (Fin G.nE)) : ℚ :=
  ∑ e ∈ s, u e * r.column e

/-- Quantify over all groupings of the finite sum. This includes every
partial sum of the dot product, irrespective of the order of the edge set. -/
def RowRegisters (u : Fin G.nE → ℚ) (T : ℚ) (z : Ray G × ℚ) (W : ℕ) : Prop :=
  IntegerProducts W T z.2 ∧ IntegerProducts W 0 (projection u z.1) ∧
  (∀ e, IntegerProducts W (u e) (z.1.column e : ℚ)) ∧
  (∀ s, numdenWidth (partialProjection u z.1 s) ≤ W) ∧
  ∀ s t, IntegerProducts W (partialProjection u z.1 s) (partialProjection u z.1 t)

/-- The zero-direction branch returns without selecting a column. The moving
branch tests the path and slack rows of its actual oracle reply. -/
def Scan {c : Fin G.nE → ℕ} {rs : List (Ray G)} (b : Fin G.nE → ℕ)
    (hn : 0<n) (hm : 0<m) (W : ℕ) : Direction G c rs → Prop
  | .zero .. => True
  | .move _ _ u _ _ _ _ _ _ =>
    let p := RoundedGridReply.reply hn hm b
    let rows := pool b p.den p.paths
    let T : ℚ := threshold G.nE
    let seen := tested u T rows
    select u T seen = select u T rows ∧
      (findWithWork u T rows).2 = (seen.map (fun z => (dotWithWork u z.1).2 + 2)).sum ∧
      ∀ z ∈ seen, RowRegisters u T z W

private theorem IntegerProducts.mono {B W : ℕ} {x y : ℚ} (h : IntegerProducts B x y)
    (le : B ≤ W) : IntegerProducts W x y :=
  ⟨h.left.trans le, h.right.trans le, h.denominator.trans le, h.numeratorProduct.trans le,
    h.numeratorSum.trans le,
    fun g => ⟨((h.addAfterDivision g).1).trans le, ((h.addAfterDivision g).2).trans le⟩,
    fun g₁ g₂ => ⟨((h.mulAfterDivision g₁ g₂).1).trans le, ((h.mulAfterDivision g₁ g₂).2).trans le⟩⟩

private theorem RowRegisters.mono {B W : ℕ} {u : Fin G.nE → ℚ} {T : ℚ} {z : Ray G × ℚ}
    (h : RowRegisters u T z B) (le : B ≤ W) : RowRegisters u T z W :=
  ⟨h.1.mono le, h.2.1.mono le, fun e => (h.2.2.1 e).mono le,
    fun s => (h.2.2.2.1 s).trans le, fun s t => (h.2.2.2.2 s t).mono le⟩

theorem Scan.mono {c b : Fin G.nE → ℕ} {rs : List (Ray G)} {dir : Direction G c rs}
    {hn : 0<n} {hm : 0<m} {B W : ℕ} (h : Scan b hn hm B dir) (le : B ≤ W) :
    Scan b hn hm W dir := by
  cases dir with
  | zero => trivial
  | move => exact ⟨h.1,h.2.1,fun z hz => (h.2.2 z hz).mono le⟩

private theorem scan_registers {c : Fin G.nE → ℕ} {rs : List (Ray G)} (dir : Direction G c rs)
    (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) {A B W : ℕ} (h : DirectionRegisters A dir)
    (weights : let p := RoundedGridReply.reply hn hm b; ∀ z ∈ pool b p.den p.paths, Fits A z.2)
    (enough : A ≤ B) (thresholdBits : (threshold G.nE).size ≤ B) (one : 1 ≤ B)
    (room : B+B+2 ≤ W) : Scan b hn hm W dir := by
  cases dir with
  | zero => trivial
  | move old same u scale pos dec orth unit norm =>
    let rows := pool b (RoundedGridReply.reply hn hm b).den (RoundedGridReply.reply hn hm b).paths
    let T : ℚ := threshold G.nE
    have observed := tested_spec u T rows
    refine ⟨observed.1, observed.2.1, ?_⟩
    intro z mem
    have amount := (weights z (observed.2.2 z mem)).widen enough
    have cutoff : Fits B T := (RawProjectionBits.natFits (Nat.lt_size_self (threshold G.nE)).le).widen thresholdBits
    have zero : Fits B (0:ℚ) := (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
    have parts (s : Finset (Fin G.nE)) : Fits B (partialProjection u z.1 s) :=
      (h.2.2.2 z.1 s).widen enough
    have total : Fits B (projection u z.1) := by simpa [partialProjection,projection] using parts Finset.univ
    refine ⟨integer_products cutoff amount room, integer_products zero total room, ?_,
      fun s => (fits_length (parts s)).trans (by omega), fun s t => integer_products (parts s) (parts t) room⟩
    intro e
    have col (r : Ray G) : r.column e ≤ 2^1 := by
      cases r <;> simp [Ray.column] <;> split <;> decide
    exact integer_products ((h.2.1 e).widen enough) ((RawProjectionBits.natFits (col z.1)).widen one) room

/-- One bound, fixed before the input or capacity mode is chosen, covers the
scanner at every call of the rounded physical price search. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      ∀ a ∈ sites hn hm t, Scan (queryAt t a.rays) hn hm (C*(input G c)^k)
        (RawPriceProjection.direction t a.rays) := by
  obtain ⟨A,k,rounds⟩ := outer_search_polynomial
  refine ⟨2*A+24,k+1,?_⟩
  intro n m hn hm G c t ht a mem
  let S := input G c
  let F := S^(k+1)
  have pos : 0<S := by unfold S input; omega
  have fpos : 0<F := pow_pos pos _
  have enlarge := Nat.mul_le_mul_left A (Nat.pow_le_pow_right pos (Nat.le_succ k))
  have e : G.nE ≤ S := by unfold S input; omega
  have s : S ≤ F := Nat.le_self_pow (by omega) S
  obtain ⟨before,after⟩ := rounds hn hm G c
  have regs : RoundRegisters hn hm t a (A*S^k) := by
    rcases ht with rfl | rfl
    · exact before a mem
    · exact after a mem
  let B := A*S^k + threshold G.nE + 1
  have leTop : (threshold G.nE).size ≤ threshold G.nE := Nat.size_le.mpr Nat.lt_two_pow_self
  have room : B+B+2 ≤ (2*A+24)*F := by
    change A*S^k ≤ A*F at enlarge
    dsimp only [B,threshold]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  exact scan_registers _ hn hm _ regs.direction regs.weights (by dsimp [B]; omega)
    (by dsimp [B]; omega) (by dsimp [B]; omega) room

end Multiflow.DoubleClique.RoundedActualReads
