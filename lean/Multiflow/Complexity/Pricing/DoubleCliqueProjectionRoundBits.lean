import Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
import Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! Heights of the scalar operations in the original-price projection round:
normalizing the residual, forming each query coordinate, and comparing it
with the descending table of powers of two. -/

namespace Multiflow.DoubleClique.RawProjectionBits

open Multiflow.AlgorithmArithmeticCG (Fits)
open CapacityRays RawPriceProgress RawPriceLoop RawStepWork
open private peaks peaks_spec RawPriceProjection.normalize Decomp Decomp.residual frame applyFrame from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private powers powers_val descend descend_spec totals totals_spec from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private aggregate_size from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop

variable {n m : ℕ} {G : Network n m}

private theorem natFits {b x : ℕ} (h : x ≤ 2^b) : Fits b (x : ℚ) := by
  constructor
  · simpa using (show (x : ℤ) ≤ 2^b by exact_mod_cast h)
  · simpa using (Nat.one_le_two_pow (n := b))

private theorem absFits {b : ℕ} {x : ℚ} (h : Fits b x) : Fits b |x| := by
  rcases le_total 0 x with pos | neg
  · simpa [abs_of_nonneg pos] using h
  · simpa [abs_of_nonpos neg] using Fits.opposite h

/-- Every intermediate maximum is either zero or one of the absolute
values scanned, so comparing against the next coordinate costs no bits. -/
theorem peaksFits {d L : ℕ} (w : Fin d → ℚ) (hw : ∀ e, Fits L (w e))
    (xs : List (Fin d)) : Fits L (peaks w xs) := by
  rcases (peaks_spec w xs).2.2 with z | ⟨e, _, eq⟩
  · rw [z]
    exact natFits (x := 0) (Nat.zero_le _)
  · rw [←eq]
    exact absFits (hw e)

/-- The charged normalizer uses the residual, its absolute-value maximum,
and in the nonzero case the quotients by that maximum. -/
def NormalizedFits (L : ℕ) {c : Fin G.nE → ℕ} {rs : List (Ray G)} :
    Direction G c rs → Prop
  | .zero .. => True
  | .move _ _ u a .. => Fits L a ∧ ∀ e, Fits (L+L) (u e)

theorem normalized_fits {L : ℕ} (c : Fin G.nE → ℕ) (rs : List (Ray G))
    (dec : Decomp rs (fun e => (c e : ℚ))) (hw : ∀ e : Fin G.nE, Fits L (Decomp.residual dec)[e]) :
    NormalizedFits L (RawPriceProjection.normalize c rs dec) := by
  let w := fun e : Fin G.nE => (Decomp.residual dec)[e]
  let M := peaks w (List.finRange G.nE)
  have hM : Fits L M := peaksFits w hw (List.finRange G.nE)
  unfold RawPriceProjection.normalize
  dsimp only
  split
  · trivial
  · change Fits L M ∧ ∀ e : Fin G.nE, Fits (L+L) (Vector.ofFn (fun i => w i / M))[e]
    refine ⟨hM, ?_⟩
    intro e
    have eq : (Vector.ofFn (fun i => w i / M))[e] = w e / M := Vector.getElem_ofFn e.isLt
    rw [eq]
    exact Fits.quotient (hw e) hM

/-- Height requirement from the actual Gram-Schmidt computation, stated
on its returned residual, without imposing a bound on its quotient. -/
theorem direction_fits {L : ℕ} (c : Fin G.nE → ℕ) (rs : List (Ray G))
    (hw : ∀ e : Fin G.nE, Fits L
      (Decomp.residual (applyFrame (frame rs).1 (fun j => (c j : ℚ))).1)[e]) :
    NormalizedFits L (RawPriceProjection.directionWithWork c rs).1 :=
  normalized_fits c rs _ hw

/-- In the first pricing round the frame is empty and its residual is the
input capacity vector itself. -/
theorem first_direction_fits {L : ℕ} (c : Fin G.nE → ℕ) (h : ∀ e, c e ≤ 2^L) :
    NormalizedFits L (RawPriceProjection.directionWithWork c []).1 := by
  apply direction_fits
  intro e
  change Fits L (Vector.ofFn (fun j => (c j : ℚ)))[e]
  exact (Vector.getElem_ofFn e.isLt).symm ▸ natFits (h e)

private theorem powers_len (k : ℕ) : (powers k).2.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [powers, List.length_cons] using congrArg Nat.succ ih

private theorem powers_bound (k : ℕ) (v : ℕ) (hv : v ∈ (powers k).2) : v ≤ 2^k := by
  induction k with
  | zero => simp [powers] at hv
  | succ k ih =>
    change v ∈ (powers k).1 :: (powers k).2 at hv
    have step : 2^k ≤ (2 : ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases List.mem_cons.mp hv with rfl | tail
    · simpa only [powers_val] using step
    · exact (ih tail).trans step

/-- The two returned integers are the answer and work counter of the
published loop; the list records every rational operand used in its
comparisons and every subtraction, along the very same branches. -/
private def recorded : List ℕ → ℚ → (ℕ × ℕ) × List ℚ
  | [], x => ((0,0), [x])
  | t :: rest, x =>
    if (t:ℚ) ≤ x then
      let r := recorded rest (x-t)
      ((t+r.1.1,r.1.2+3), x :: (t:ℚ) :: r.2)
    else
      let r := recorded rest x
      ((r.1.1,r.1.2+1), x :: (t:ℚ) :: r.2)

private theorem recorded_eq (ts : List ℕ) (x : ℚ) : (recorded ts x).1 = descend ts x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    by_cases le : (t:ℚ) ≤ x
    · simp [recorded,descend,le,ih]
    · simp [recorded,descend,le,ih]

private theorem recorded_fits {A T : ℕ} {x : ℚ} (ts : List ℕ)
    (h : ∀ t ∈ ts, t ≤ 2^T) (hx : Fits A x) :
    ∀ z ∈ (recorded ts x).2, Fits (A + (T+1)*ts.length + T) z := by
  induction ts generalizing A x with
  | nil =>
    simp only [recorded, List.mem_singleton, List.length_nil, Nat.mul_zero, Nat.add_zero]
    intro z hz
    exact hz ▸ Fits.widen hx (by omega)
  | cons t ts ih =>
    have ht : Fits T (t : ℚ) := natFits (h t List.mem_cons_self)
    have tail := fun j hj => h j (List.mem_cons_of_mem _ hj)
    by_cases le : (t:ℚ) ≤ x
    · intro z hz
      simp only [recorded,if_pos le,List.mem_cons] at hz
      rcases hz with rfl | rfl | hv
      · exact Fits.widen hx (by omega)
      · exact Fits.widen ht (by omega)
      · have diff : Fits (A+T+1) (x-t) := by
          simpa only [sub_eq_add_neg] using Fits.addends hx (Fits.opposite ht)
        have hb := ih tail diff z hv
        exact Fits.widen hb (by simp only [List.length_cons,Nat.mul_succ]; omega)
    · intro z hz
      simp only [recorded,if_neg le,List.mem_cons] at hz
      rcases hz with rfl | rfl | hv
      · exact Fits.widen hx (by omega)
      · exact Fits.widen ht (by omega)
      · exact Fits.widen (ih tail hx z hv) (by simp only [List.length_cons,Nat.mul_succ]; omega)

/-- Public description of the scalar comparison trace, linked to the
actual integer answer and operation count in the first conjunct below. -/
def descentTrace (k : ℕ) (x : ℚ) := recorded (powers k).2 x

theorem descentTrace_spec (k A : ℕ) (x : ℚ) (hx : Fits A x) :
    (descentTrace k x).1 = descend (powers k).2 x ∧
      ∀ z ∈ (descentTrace k x).2, Fits (A + (k+1)*k + k) z := by
  refine ⟨recorded_eq _ _, ?_⟩
  simpa only [descentTrace,powers_len] using (recorded_fits (powers k).2 (powers_bound k) hx)

/-- The constants read at the start of one query coordinate. All depend
only on graph parameters and the number of retained rays. -/
def parameterBits (E H r : ℕ) := (radius E H + penalty E H + 2*r).size

def workingBits (E H r L : ℕ) :=
  let T := parameterBits E H r
  (T+L) + (T+T) + 1

def queryBits (E H r L : ℕ) :=
  let k := (queryLimit E H r).log2 + 1
  workingBits E H r L + (k+1)*k + k

/-- Trace of one coordinate of the original-capacity query. Its integer
answer is the actual vector entry returned by `RawStepWork.moving`. -/
def movingTrace (old : Pool G) (u : Fin G.nE → ℚ) (H : ℕ) (e : Fin G.nE) :
    ℕ × List ℚ :=
  let M := radius G.nE H
  let B := penalty G.nE H
  let v := aggregate (old.map Prod.fst) e
  let a := (M:ℚ) * u e
  let b := ((B*v:ℕ):ℚ)
  let call := descentTrace ((queryLimit G.nE H old.length).log2+1) (a+b)
  (call.1.1, (M:ℚ) :: u e :: (B:ℚ) :: (v:ℚ) :: a :: b :: call.2)

theorem movingTrace_value (old : Pool G) (u : Fin G.nE → ℚ) (H : ℕ) (e : Fin G.nE) :
    (movingTrace old u H e).1 = (moving old u H).1[e] := by
  rw [(moving_spec old u H).1]
  simp only [movingTrace,descentTrace,recorded_eq, (descend_spec ..).1, query, queryLimit,
    Nat.cast_mul]

theorem movingTrace_fits (old : Pool G) (u : Fin G.nE → ℚ) (H L : ℕ) (e : Fin G.nE)
    (h : Fits L (u e)) : ∀ z ∈ (movingTrace old u H e).2,
        Fits (queryBits G.nE H old.length L) z := by
  let E := G.nE
  let r := old.length
  let M := radius E H
  let B := penalty E H
  let v := aggregate (old.map Prod.fst) e
  let T := parameterBits E H r
  let A := workingBits E H r L
  let k := (queryLimit E H r).log2 + 1
  have upper : M+B+2*r ≤ 2^T := (Nat.lt_size_self _).le
  have hM : Fits T (M:ℚ) := natFits (by omega)
  have hB : Fits T (B:ℚ) := natFits (by omega)
  have rcap : v ≤ 2*r := by simpa [v, r] using aggregate_size (old.map Prod.fst) e
  have hv : Fits T (v:ℚ) := natFits (by omega)
  have ha := Fits.product hM h
  have hb : Fits (T+T) ((B*v:ℕ):ℚ) := by simpa only [Nat.cast_mul] using Fits.product hB hv
  have hab : Fits A ((M:ℚ)*u e + ((B*v:ℕ):ℚ)) := Fits.addends ha hb
  let cap := queryBits E H r L
  have uncap : cap = (T+L)+(T+T)+1+(k+1)*k+k := rfl
  intro z hz
  change z ∈ (M:ℚ) :: u e :: (B:ℚ) :: (v:ℚ) :: ((M:ℚ)*u e) ::
    ((B*v:ℕ):ℚ) :: (descentTrace k ((M:ℚ)*u e+((B*v:ℕ):ℚ))).2 at hz
  change Fits cap z
  simp only [List.mem_cons] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | hz
  · exact Fits.widen hM (by omega)
  · exact Fits.widen h (by omega)
  · exact Fits.widen hB (by omega)
  · exact Fits.widen hv (by omega)
  · exact Fits.widen ha (by omega)
  · exact Fits.widen hb (by omega)
  · exact (descentTrace_spec k A _ hab).2 z hz

open GeneratorAssembly
open private loadUnits_le row_le_loadUnits uses_some_edge sublist_loadUnits_le from
  Multiflow.Complexity.Registers.DoubleCliquePathBitSize
open private dotWithWork dot_spec rowsWithWork rows_spec from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork

/-- Every partial accumulation of multiplicities in the actual bounded
oracle reply is bounded on its physical edge, for any positive reply grid. -/
theorem partial_load_fits {c : Fin G.nE → ℕ} {ps part : Counts G}
    {den B D : ℕ} (hk : 0 < den) (hd : den ≤ 2^D) (hc : ∀ e, c e ≤ 2^B)
    (valid : Feasible G c (interpret den ps)) (sub : part.Sublist ps) (e : Fin G.nE) :
    Fits (D+B) (RawPaths.loadUnits part e : ℚ) := by
  apply natFits
  calc
    _ ≤ RawPaths.loadUnits ps e := sublist_loadUnits_le sub e
    _ ≤ den * c e := loadUnits_le hk valid e
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul hd (hc e)

/-- The path/slack amounts stored and compared by `choose`. These bounds
also cover the partial loads, their divisions by the grid, the remaining
capacity, and its final division by two. -/
theorem choose_amounts_fits {c : Fin G.nE → ℕ} {ps : Counts G}
    {den B D : ℕ} (hk : 0 < den) (hd : den ≤ 2^D) (hc : ∀ e, c e ≤ 2^B)
    (valid : Feasible G c (interpret den ps)) :
    (∀ e : Fin G.nE, Fits (D+B+D) ((RawPaths.loadUnits ps e : ℚ) / den) ∧
      Fits (B+(D+B+D)+1) ((c e:ℚ) - (RawPaths.loadUnits ps e : ℚ) / den)) ∧
    (∀ z ∈ (rowsWithWork c den ps).1, Fits (B+(D+B+D)+2) z.2) := by
  have operand (e : Fin G.nE) :=
    Fits.quotient (partial_load_fits hk hd hc valid (List.Sublist.refl ps) e) (natFits hd)
  have diff (e : Fin G.nE) : Fits (B+(D+B+D)+1)
      ((c e : ℚ) - (RawPaths.loadUnits ps e : ℚ) / den) := by
    simpa only [sub_eq_add_neg] using Fits.addends (natFits (hc e)) (Fits.opposite (operand e))
  refine ⟨fun e => ⟨operand e, diff e⟩, ?_⟩
  rw [(rows_spec c den ps).1]
  intro z hz
  rcases List.mem_append.mp hz with path | slack
  · obtain ⟨row, mem, rfl⟩ := List.mem_map.mp path
    obtain ⟨e, uses⟩ := uses_some_edge row.1
    have bound : row.2 ≤ 2^(D+B) := calc
      _ ≤ RawPaths.loadUnits ps e := row_le_loadUnits mem uses
      _ ≤ den*c e := loadUnits_le hk valid e
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul hd (hc e)
    apply Fits.widen (Fits.quotient (natFits bound) (natFits hd))
    omega
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp slack
    convert Fits.quotient (diff e) (natFits (b := 1) (x := 2) (by decide)) using 1

/-- All rational products and all sub-sums of a ray's directional dot
product, along with the threshold used by the actual `choose` test. -/
theorem choose_dot_fits (u : Fin G.nE → ℚ) (r : Ray G) (L : ℕ) (hu : ∀ e, Fits L (u e)) :
    (∀ e, Fits (L+1) (u e * r.column e)) ∧
    (∀ s : Finset (Fin G.nE), Fits ((L+2)*s.card) (∑ e ∈ s, u e * r.column e)) ∧
    Fits ((L+2)*G.nE) (dotWithWork u r).1 ∧
    Fits (threshold G.nE).size (threshold G.nE : ℚ) := by
  classical
  have term (e : Fin G.nE) : Fits (L+1) (u e*r.column e) := by
    apply Fits.product (hu e)
    apply natFits
    change r.column e ≤ 2
    cases r <;> simp [Ray.column] <;> split <;> decide
  have subs (s : Finset (Fin G.nE)) :
      Fits ((L+2)*s.card) (∑ e ∈ s, u e*r.column e) := by
    induction s using Finset.induction_on with
    | empty => simpa using (natFits (b := 0) (x := 0) (by decide))
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_not_mem ha]
      convert Fits.addends (term a) ih using 1
      ring
  refine ⟨term, subs, ?_, natFits (Nat.lt_size_self _).le⟩
  rw [(dot_spec u r).1]
  simpa only [Finset.card_univ, Fintype.card_fin, projection] using subs Finset.univ

end Multiflow.DoubleClique.RawProjectionBits
