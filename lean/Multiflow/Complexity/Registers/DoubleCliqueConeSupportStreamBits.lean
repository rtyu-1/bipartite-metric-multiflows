import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionLayerBits
import Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits
import Multiflow.Complexity.Pricing.DoubleCliqueInitialPoolBits

/-! The capacity cone inserts actual paths and edge slacks one at a time.
The basis after an insertion represents precisely the rows already read.
Solving this identity on independent physical columns bounds its rational
weights directly from the input, uniformly over the number of pivots. -/

namespace Multiflow.DoubleClique.ConeSupportStreamBits
open CapacityRays RawPriceProgress SupportPivot ProjectionGramBits
open Multiflow.AlgorithmArithmeticCG (Fits ZVec castVec)
open private Decomp Decomp.mk Decomp.coeff expand dot from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private plus intTimes from Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits
variable {n m : ℕ} {G : Network n m}

private theorem basis_integral_coordinates (B : Basis G) (a : Fin B.size → ℚ) (u : ZVec G.nE)
    (rep : ∀ e, castVec u e = ∑ i, a i*column (B.ray i) e)
    (L : ℕ) (hu : ∀ e, |u e|≤2^L) (i : Fin B.size) :
    Fits (projectionBits G.nE L) (a i) := by
  let rs := List.ofFn B.ray
  let idx : Fin rs.length ≃ Fin B.size := finCongr List.length_ofFn
  have get (j : Fin rs.length) : rs.get j=B.ray (idx j) := by
    simp [rs,idx,List.get_eq_getElem]; rfl
  have ind : LinearIndependent ℚ (fun j : Fin rs.length => column (rs.get j)) := by
    simpa only [get] using B.independent.comp idx idx.injective
  let cs := Vector.ofFn fun j : Fin rs.length => a (idx j)
  let res := Vector.replicate G.nE (0:ℚ)
  let dec : Decomp rs (castVec u) := Decomp.mk res cs (by
    intro e
    simp only [res,cs,Fin.getElem_fin,Vector.getElem_replicate,zero_add,expand,
      Vector.getElem_ofFn,get]
    exact (rep e).trans (idx.sum_comp (fun i => a i*column (B.ray i) e)).symm) (by
    intros; simp [res,dot])
  have h := (decomp_fits rs ind u L hu dec).1 (idx.symm i)
  change Fits _ cs[(idx.symm i).val] at h
  simpa only [cs,Vector.getElem_ofFn,idx.apply_symm_apply] using h

private theorem scaled_integer (q : ℚ) (D : ℕ) (div : q.den ∣ D) :
    ∃ z : ℤ, (z:ℚ)=(D:ℚ)*q := by
  obtain ⟨k,eq⟩ := div
  have val := (div_eq_iff (by exact_mod_cast q.den_pos.ne' : (q.den:ℚ)≠0)).mp q.num_div_den
  refine ⟨k*q.num,?_⟩
  rw [eq,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,val]
  ring

def weightBits (E A B : ℕ) := projectionBits E (B+A)+B

/-- This is a fresh bound at each state: it uses the original denominator
and that prefix's represented edge vector, not the preceding basis. -/
theorem basis_weights (B : Basis G) (D A H : ℕ) (pos : 0<D) (size : D≤2^H)
    (div : ∀ e, (B.rep e).den ∣ D) (mag : ∀ e, |B.rep e|≤(2:ℚ)^A) (i : Fin B.size) :
    Fits (weightBits G.nE A H) (B.weight i) := by
  choose u eq using fun e => scaled_integer (B.rep e) D (div e)
  have ints (e) : |u e|≤(2:ℤ)^(H+A) := by
    have bound : |(u e:ℚ)| ≤ (2:ℚ)^(H+A) := by
      rw [eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_add]
      exact mul_le_mul (by exact_mod_cast size) (mag e) (abs_nonneg _) (by positivity)
    exact_mod_cast bound
  have rep (e : Fin G.nE) : castVec u e =
      ∑ j, ((D:ℚ)*B.weight j)*column (B.ray j) e := by
    change (u e:ℚ)=_
    rw [eq,Basis.rep,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc ..).symm)
  have scaled := basis_integral_coordinates B _ u rep _ ints i
  have castD : Fits H (D:ℚ) := int_fits (D:ℤ) H (by simpa using (show (D:ℤ)≤2^H by exact_mod_cast size))
  have out := Fits.quotient scaled castD
  simpa only [weightBits,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne' : (D:ℚ)≠0)] using out

private theorem represented_den (rows : Pool G) (D : ℕ)
    (each : ∀ z∈rows,z.2.den ∣ D) (e : Fin G.nE) : (represented rows e).den ∣ D := by
  induction rows with
  | nil => simp [represented]
  | cons z zs ih =>
    change (z.2*(z.1.column e:ℚ)+represented zs e).den ∣ D
    rw [mul_comm z.2]
    exact plus (intTimes _ (each z List.mem_cons_self)) (ih (fun w hw => each w (List.mem_cons_of_mem _ hw)))

private theorem represented_le {part rows : Pool G} (sub : part.Sublist rows)
    (nn : ∀ z∈rows,0≤z.2) (e : Fin G.nE) : represented part e≤represented rows e := by
  induction sub with
  | slnil => rfl
  | cons z sub ih =>
    have pos := mul_nonneg (nn z List.mem_cons_self) (Nat.cast_nonneg (α:=ℚ) (z.1.column e))
    exact (ih (fun w hw => nn w (List.mem_cons_of_mem _ hw))).trans (le_add_of_nonneg_left pos)
  | cons₂ z sub ih =>
    exact add_le_add_left (ih (fun w hw => nn w (List.mem_cons_of_mem _ hw))) _

/-- Every suffix is the exact input of one recursive call of solve.
The bound also holds on every sublist, which covers returned intermediate
bases for any insertion order without counting their lengths. -/
theorem stream_weight (rows : Pool G) (nn : ∀ z∈rows,0≤z.2) (D A H : ℕ)
    (pos : 0<D) (size : D≤2^H) (each : ∀ z∈rows,z.2.den ∣ D)
    (height : ∀ e, represented rows e≤(2:ℚ)^A) {part : Pool G} (sub : part.Sublist rows)
    (i : Fin (solve part (fun w hw => nn w (sub.subset hw))).basis.size) :
    Fits (weightBits G.nE A H) ((solve part (fun w hw => nn w (sub.subset hw))).basis.weight i) := by
  let out := solve part (fun w hw => nn w (sub.subset hw))
  apply basis_weights out.basis D A H pos size _ _ i
  · intro e; rw [out.rep]; exact represented_den _ D (fun w hw => each w (sub.subset hw)) e
  · intro e
    have nonneg : 0≤represented part e := by
      unfold represented
      apply List.sum_nonneg
      intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (nn w (sub.subset hw)) (Nat.cast_nonneg _)
    rw [out.rep,abs_of_nonneg nonneg]
    exact (represented_le sub nn e).trans (height e)

open private Position Position.inside Position.outside locate ratioMin from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open Multiflow.AlgorithmArithmeticCG.TraceBits
open private sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private dist_le_two from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport

private def direction {k : ℕ} (q : Fin k → ℚ) : Fin (k+1) → ℚ := Fin.cons 1 (fun j => -q j)

private def objective {k : ℕ} (r : Fin k → Ray G) (v : Fin k → ℚ) :=
  ∑ i, v i * (2*((r i).reward:ℚ))

private def oriented {k : ℕ} (r : Fin k → Ray G) (v : Fin k → ℚ) (i : Fin k) :=
  (Vector.ofFn (fun j => if decide (objective r v ≤ 0) then v j else -v j))[i]

/-- Intermediate arithmetic of the actual dependent insertion. Every candidate
divisor is covered. In particular the bound applies to the minimizer used
by ratioMin and to the multiply-subtracts before the old pivot is removed. -/
structure PivotRegisters {k : ℕ} (r : Fin k → Ray G) (w v : Fin k → ℚ) (A L : ℕ) : Prop where
  directions : ∀ i, Fits L (v i) ∧ Fits L (oriented r v i)
  gains : ∀ i, Fits (L+2) (v i*(2*((r i).reward:ℚ)))
  partialGain : ∀ list : List (Fin k), list.length≤k →
    Fits ((L+3)*k) ((list.map fun i => v i*(2*((r i).reward:ℚ))).sum)
  gain : Fits ((L+3)*k) (objective r v)
  ratios : ∀ j, Fits (A+L) (w j/oriented r v j)
  products : ∀ j i, Fits (A+L+L) ((w j/oriented r v j)*oriented r v i)
  weights : ∀ j i, Fits (A+(A+L+L)+1) (w i-(w j/oriented r v j)*oriented r v i)

theorem PivotRegisters.chosen {k : ℕ} {r : Fin k → Ray G} {w v : Fin k → ℚ} {A L : ℕ}
    (h : PivotRegisters r w v A L) (hit : ∃ i,0<oriented r v i) :
    let j := (ratioMin w (oriented r v) hit).val
    let t := w j / oriented r v j
    Fits (A+L) t ∧ ∀ i, Fits (A+L+L) (t*oriented r v i) ∧
      Fits (A+(A+L+L)+1) (w i-t*oriented r v i) :=
  ⟨h.ratios _, fun i => ⟨h.products _ i,h.weights _ i⟩⟩

private theorem pivot_registers {k : ℕ} (r : Fin k → Ray G) (w v : Fin k → ℚ)
    (A L : ℕ) (hw : ∀ i, Fits A (w i)) (hv : ∀ i, Fits L (v i)) :
    PivotRegisters r w v A L := by
  have signed (i) : Fits L (oriented r v i) := by
    unfold oriented
    simp only [Fin.getElem_fin,Vector.getElem_ofFn]
    split
    · exact hv _
    · exact (hv _).opposite
  have reward (i) : (r i).reward ≤ 2 := by
    cases r i with
    | path p => exact dist_le_two p.src p.dst
    | slack _ => norm_num [Ray.reward]
  have gain (i) : Fits (L+2) (v i*(2*((r i).reward:ℚ))) := by
    apply Fits.product (hv i)
    have lim : 2*((r i).reward:ℤ) ≤ 2^2 := by have := reward i; omega
    convert int_fits (2*((r i).reward:ℤ)) 2 (by rwa [abs_of_nonneg (by positivity)]) using 1; norm_num
  have ratio (j) := Fits.quotient (hw j) (signed j)
  have prod (j i) := Fits.product (ratio j) (signed i)
  refine ⟨fun i=>⟨hv i,signed i⟩,gain,?_,sumFits _ _ gain,ratio,prod,?_⟩
  · intro list size
    exact (Fits.listSum list _ _ (fun i _=>gain i)).widen (Nat.mul_le_mul_left _ size)
  · intro j i
    simpa only [sub_eq_add_neg] using Fits.addends (hw i) (prod j i).opposite

def InsertionRegisters (B : Basis G) (z : Ray G × ℚ) (A : ℕ) : Prop :=
  match (locate B z.1).1 with
  | .outside _ => True
  | .inside q _ =>
    (∀ i, Fits (projectionBits G.nE 1) (q i)) ∧
    PivotRegisters (Fin.cons z.1 B.ray) (Fin.cons z.2 B.weight) (direction q) A (projectionBits G.nE 1)

set_option maxHeartbeats 600000 in
theorem insertion_registers (B : Basis G) (z : Ray G × ℚ) (A : ℕ)
    (old : ∀ i, Fits A (B.weight i)) (newWeight : Fits A z.2) : InsertionRegisters B z A := by
  unfold InsertionRegisters
  split
  · trivial
  · rename_i q eqn decision
    let u : ZVec G.nE := fun e => (z.1.column e:ℤ)
    have mag (e) : |u e|≤(2:ℤ)^1 := by
      have bound : ((z.1.column e):ℤ)≤2 := by exact_mod_cast column_le_two z.1 e
      simpa only [u,Int.abs_natCast,pow_one] using bound
    have weights (i) : Fits (projectionBits G.nE 1) (q i) :=
      basis_integral_coordinates B q u (fun e => by simpa [castVec,u,column] using (eqn e).symm) 1 mag i
    refine ⟨weights,pivot_registers _ _ _ _ _ ?_ ?_⟩
    · intro i
      refine Fin.cases (motive:=fun i => Fits A (Fin.cons (α:=fun _ : Fin (B.size+1) => ℚ) z.2 B.weight i))
        ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using newWeight
      · simpa only [Fin.cons_succ] using old j
    · intro i
      apply Fin.cases (motive:=fun i => Fits (projectionBits G.nE 1) (direction q i)) _ _ i
      · simpa only [direction,Fin.cons_zero] using (show Fits 0 (1:ℚ) by norm_num [Fits]).widen (Nat.zero_le (projectionBits G.nE 1))
      · exact fun j => by simpa only [direction,Fin.cons_succ] using (weights j).opposite

/-- Bounds for every insertion reached in solve. The recursive call reads
the tail first, so the current basis is the actual result for that suffix. -/
theorem stream_insertion (rows : Pool G) (nn : ∀ z∈rows,0≤z.2) (D A H : ℕ)
    (pos : 0<D) (size : D≤2^H) (each : ∀ z∈rows,z.2.den ∣ D ∧ |z.2|≤(2:ℚ)^A)
    (height : ∀ e, represented rows e≤(2:ℚ)^A) {z : Ray G × ℚ} {zs : Pool G}
    (sub : (z::zs).Sublist rows) :
    InsertionRegisters (solve zs (fun w hw => nn w (sub.subset (List.mem_cons_of_mem _ hw)))).basis z
      (weightBits G.nE A H+(A+H)) := by
  have tail := (List.Sublist.cons z (List.Sublist.refl zs)).trans sub
  have mem := each z (sub.subset List.mem_cons_self)
  apply insertion_registers
  · exact fun i => (stream_weight rows nn D A H pos size (fun x hx => (each x hx).1) height tail i).widen (Nat.le_add_right ..)
  · exact (RepairStateBits.fits_of_height ((Nat.le_of_dvd pos mem.1).trans size) mem.2).widen (Nat.le_add_left ..)

open private entry entry_spec frame from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open ProjectionLayerBits

/-- The column-location computation shared by streaming pivots and the
subsequent insertion of slack axes. The bounds include the construction
of the frame and all Gram–Schmidt operations on the incoming column. -/
theorem locate_layers (B : Basis G) (r : Ray G) :
    let rs := List.ofFn B.ray
    let t := layerBits G.nE (projectionBits G.nE 1)
    ConstructionBounds rs t ∧
      ApplicationBounds (frame rs).1 (fun e : Fin G.nE => ((Vector.ofFn (entry r))[e]).1) t := by
  let rs := List.ofFn B.ray
  let idx : Fin rs.length ≃ Fin B.size := finCongr List.length_ofFn
  have get (j : Fin rs.length) : rs.get j=B.ray (idx j) := by simp [rs,idx,List.get_eq_getElem]; rfl
  have ind : LinearIndependent ℚ (fun j : Fin rs.length => column (rs.get j)) := by
    simpa only [get] using B.independent.comp idx idx.injective
  let u : ZVec G.nE := fun e => (r.column e:ℤ)
  have sz (e) : |u e|≤(2:ℤ)^1 := by
    have bound : (r.column e:ℤ)≤2 := by exact_mod_cast column_le_two r e
    simpa only [u,Int.abs_natCast,pow_one] using bound
  have eq : (fun e : Fin G.nE => ((Vector.ofFn (entry r))[e]).1) = castVec u := by
    funext e; simp [u,castVec,column,(entry_spec r e).1]
  exact ⟨construction_bounds rs ind 1 le_rfl,eq ▸ application_bounds (frame rs).1 ind u 1 le_rfl sz⟩

open private positiveRows from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
open CompactTightSystem

/-- Arithmetic along all actual calls of solve. The empty suffix is included
in the state bound. A nonempty suffix contributes the attempted insertion
of its head after the recursive result for the remaining tail. -/
structure StreamRegisters (rows : Pool G) (nn : ∀ z∈rows,0≤z.2) (A H : ℕ) : Prop where
  state : ∀ part, part <:+ rows → ∀ (nf : ∀ w∈part,0≤w.2) (i : Fin (solve part nf).basis.size),
    Fits (weightBits G.nE A H) ((solve part nf).basis.weight i)
  step : ∀ z zs, (z::zs) <:+ rows → ∀ (nf : ∀ w∈zs,0≤w.2),
    InsertionRegisters (solve zs nf).basis z (weightBits G.nE A H+(A+H))

theorem positive_stream (rows : Pool G) (nn : ∀ z∈rows,0≤z.2) (D A H : ℕ)
    (pos : 0<D) (size : D≤2^H) (each : ∀ z∈rows,z.2.den ∣ D ∧ |z.2|≤(2:ℚ)^A)
    (height : ∀ e, represented rows e≤(2:ℚ)^A) :
    StreamRegisters (positiveRows rows) (fun w hw => nn w (List.mem_filter.mp hw).1) A H := by
  have filtered : (positiveRows rows).Sublist rows := List.filter_sublist
  refine ⟨fun part suffix nf i => stream_weight rows nn D A H pos size (fun w hw => (each w hw).1)
    height (suffix.sublist.trans filtered) i,?_⟩
  exact fun z zs suffix nf => stream_insertion rows nn D A H pos size each height (suffix.sublist.trans filtered)

/-- The input to measuredBasis in the four-grid solver: the capacities
are doubled, the actual checked path list is parsed, and only positive
entries of that precise pool are passed to SupportPivot.solve. -/
theorem general_stream (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let A := (Finset.univ.sup c).size+1
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) A
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let cert := RoundedOriginalSolver.certificate hn hm d
    let ps := (parsed d cert.val cert.property).value.val
    let rows := positiveRows (pool d cert.val.pathDen ps)
    StreamRegisters rows (fun _ hz => le_of_lt (of_decide_eq_true (List.mem_filter.mp hz).2)) A (H+1) := by
  let A := (Finset.univ.sup c).size+1
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  let cert := RoundedOriginalSolver.certificate hn hm d
  let ps := (parsed d cert.val cert.property).value.val
  have feasible := (parsed d cert.val cert.property).value.property.2.1
  have shared := InitialPoolBits.general_shared hn hm c
  apply positive_stream _ (pool_nonnegative d cert.val.pathDen ps feasible) (2*cert.val.pathDen)
    A _ shared.1 shared.2.1 shared.2.2
  intro e
  rw [represented_pool]
  have cap : d e ≤ 2^A := by
    dsimp only [d,A]; rw [StrongSparseSpectrum.doubledTable_eq,pow_succ]
    change 2*c e ≤ _
    rw [Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ ((Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le)
  exact_mod_cast cap

/-- The same actual half-grid fallback starts the stream with the
original, undoubled integral capacities. -/
theorem euler_stream (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let A := (Finset.univ.sup c).size
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) A
    let cert := RoundedOriginalSolver.certificate hn hm c
    let ps := (parsed c cert.val cert.property).value.val
    let rows := positiveRows (pool c cert.val.pathDen ps)
    StreamRegisters rows (fun _ hz => le_of_lt (of_decide_eq_true (List.mem_filter.mp hz).2)) A (H+1) := by
  let A := (Finset.univ.sup c).size
  let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) A
  let cert := RoundedOriginalSolver.certificate hn hm c
  let ps := (parsed c cert.val cert.property).value.val
  have feasible := (parsed c cert.val cert.property).value.property.2.1
  have cap (e) : c e≤2^A := (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
  obtain ⟨pos,den,_⟩ := CompactDecodeBits.physical_weights hn hm c
  have twice : 2*cert.val.pathDen≤2^(H+1) := by
    rw [pow_succ,Nat.mul_comm 2]; exact Nat.mul_le_mul_right _ den
  apply positive_stream _ (pool_nonnegative c cert.val.pathDen ps feasible) (2*cert.val.pathDen)
    A (H+1) (Nat.mul_pos (by decide) pos) twice (InitialPoolBits.pool_shared H A c _ ps pos den cap feasible)
  intro e; rw [represented_pool]; exact_mod_cast cap e

end Multiflow.DoubleClique.ConeSupportStreamBits
