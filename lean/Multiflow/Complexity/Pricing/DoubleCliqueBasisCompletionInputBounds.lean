import Multiflow.Complexity.Pricing.DoubleCliqueBasisCompletionExecution
import Multiflow.Complexity.Registers.DoubleCliqueStreamInputRegisters

/-! The slack membership tests that complete the independent positive basis
are distinct from the earlier insertions into the path and slack pool.
The number and growth of bases do not enter the bit bound. -/
namespace Multiflow.DoubleClique.BasisCompletionExecution

open CapacityRays GeneratorAssembly ProjectionLayerBits ProjectionGramBits
open RawPriceProgress
open Multiflow.AlgorithmArithmeticCG (Fits)
open private projectRay from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private Decomp.coeff Decomp.residual frame entry from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private positive from Multiflow.Complexity.Pricing.DoubleCliqueBasisCompletionExecution
open private positiveRows from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
open private price_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction

variable {n m : ℕ} {G : Network n m}

def Lookup (v : Site G) (W : ℕ) : Prop :=
  let rs := List.ofFn v.basis.ray
  let t := layerBits G.nE (projectionBits G.nE 1)
  let r : Ray G := .slack v.edge
  ConstructionBounds rs t ∧
    ApplicationBounds (frame rs).1 (fun i : Fin G.nE => ((Vector.ofFn (entry r))[i]).1) t ∧
    (let dec := (projectRay (frame rs).1 r).1
     (∀ i : Fin rs.length, Fits t (Decomp.coeff dec)[i]) ∧
       ∀ e : Fin G.nE, Fits t (Decomp.residual dec)[e]) ∧ t+1≤W

theorem lookup (v : Site G) : Lookup v (100*(2+G.nE)^3) := by
  obtain ⟨build,applyFrame⟩ := ConeSupportStreamBits.locate_layers v.basis (.slack v.edge)
  let rs := List.ofFn v.basis.ray
  let idx : Fin rs.length ≃ Fin v.basis.size := finCongr List.length_ofFn
  have entryEq (i : Fin rs.length) : rs.get i=v.basis.ray (idx i) := by
    simp [rs,idx,List.get_eq_getElem]; rfl
  have ind : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)) := by
    simpa only [entryEq] using v.basis.independent.comp idx idx.injective
  let L := projectionBits G.nE 1
  have le : L ≤ layerBits G.nE L := by unfold layerBits; omega
  have raw := pivot_fits rs ind (.slack v.edge) 1 le_rfl (projectRay (frame rs).1 (.slack v.edge)).1
  refine ⟨build,applyFrame,⟨fun i => (raw.1 i).widen le,fun e => (raw.2 e).widen le⟩,?_⟩
  unfold layerBits projectionBits
  ring_nf
  omega

set_option maxHeartbeats 1200000 in
/-- The exact parsed table determines the initial pool and the returned
frame. All calls of the completion loop on this table are listed, in order.
The graph-only cubic bit bound also holds on the doubled input. -/
theorem original (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) :
    let cert := RoundedOriginalSolver.certificate hn hm c
    let a := initial G cert.val
    let ok := check_initial G c cert.val cert.property
    let ps := (parsed c cert.val cert.property).value.val
    ∃ (valid : Feasible G c (interpret a.pathDen ps)) (adm : Admissible G a.price)
      (opt : value (interpret a.pathDen ps) = dualCost G c a.price),
      let list := sites c a.pathDen ps a.price valid adm opt
      let b := measuredBasis c a.pathDen ps a.price valid adm opt
      list.map Site.edge = List.finRange G.nE ∧
        b.ops = ps.length+G.nE*(ps.length*(G.nE+3)+4)+(pool c a.pathDen ps).length+
          (positive c a.pathDen ps valid).ops+(list.map Site.charge).sum ∧
        (SparseCapacityReduction.prepareCone c even a ok).setup.value=(measuredStart b.value even).value ∧
        ∀ v∈list, Lookup v (100*(2+G.nE)^3) := by
  let cert := RoundedOriginalSolver.certificate hn hm c
  let a := initial G cert.val
  let ok := check_initial G c cert.val cert.property
  let read := parsed c cert.val cert.property
  let ps := read.value.val
  obtain ⟨qs,h,_,feas,adm,opt⟩ := OutputCheck.check_primal_dual G c a.pathDen a.paths a.dualDen a.lengths ok
  have same : qs=ps := Option.some.inj (h.symm.trans read.value.property.1)
  subst qs
  rw [←price_eq] at adm opt
  refine ⟨feas,adm,opt,?_,?_,?_,fun v _ => lookup v⟩
  · exact (measured c a.pathDen ps a.price feas adm opt).1
  · exact (measured c a.pathDen ps a.price feas adm opt).2.1
  · exact InitialPoolBits.frame_from_rows c even a ok ps h feas adm opt

private theorem copied_from_stream (t : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G t (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps) = dualCost G t l) (W : ℕ)
    (width : StreamInputRegisters.Stream (positiveRows (pool t d ps)) W) :
    let out := run (starting t d ps l valid adm opt) (List.finRange G.nE)
    (∀ v∈out.2, ∀ i, InputPolynomial.numdenWidth (v.basis.weight i)≤W+1) ∧
      ∀ i, InputPolynomial.numdenWidth (out.1.weight i)≤W+1 := by
  let rows := positiveRows (pool t d ps)
  have self : rows <:+ rows := ⟨[],rfl⟩
  let nn : ∀ w∈rows,0≤w.2 := fun w hw => le_of_lt (of_decide_eq_true (List.mem_filter.mp hw).2)
  have kept := width.states rows self nn
  refine carried (fun w => InputPolynomial.numdenWidth w ≤ W+1) ?_ (starting t d ps l valid adm opt) _ ?_
  · simp [InputPolynomial.numdenWidth]
  · exact fun i => (kept i).trans (Nat.le_succ _)

set_option maxHeartbeats 600000 in
/-- All weights copied into the tested and returned frames have original-input
polynomial width. Zero is the only added weight when a slack is independent. -/
theorem weights :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      let cert := RoundedOriginalSolver.certificate hn hm t
      let a := initial G cert.val
      let ps := (parsed t cert.val cert.property).value.val
      ∀ (valid : Feasible G t (interpret a.pathDen ps)) (adm : Admissible G a.price)
        (opt : value (interpret a.pathDen ps) = dualCost G t a.price),
        let out := run (starting t a.pathDen ps a.price valid adm opt) (List.finRange G.nE)
        let W := C*(InputPolynomial.input G c)^k+1
        (∀ v∈out.2, ∀ i, InputPolynomial.numdenWidth (v.basis.weight i)≤W) ∧
          ∀ i, InputPolynomial.numdenWidth (out.1.weight i)≤W := by
  obtain ⟨C,k,h⟩ := StreamInputRegisters.both
  refine ⟨C,k,?_⟩
  intro n m hn hm G c t mode
  let W := C*(InputPolynomial.input G c)^k
  have width : StreamInputRegisters.Registers hn hm t W := by
    obtain ⟨p,q⟩ := h hn hm G c
    exact mode.elim (fun eq => eq.symm ▸ p) (fun eq => eq.symm ▸ q)
  dsimp only
  intro valid adm opt
  exact copied_from_stream _ _ _ _ valid adm opt W width.2.2.2.2

end Multiflow.DoubleClique.BasisCompletionExecution
