import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalPriceVisits
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionIntermediateReads
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedActualReads
import Multiflow.Complexity.Rounding.DoubleCliqueSignedAnchorInput
import Multiflow.Complexity.Rounding.DoubleCliqueSignSelectionReads
import Multiflow.Complexity.Rounding.DoubleCliqueRepairResetWrites
import Multiflow.Complexity.Registers.DoubleCliqueOriginalScalarRead
import Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionTrace
import Multiflow.Complexity.Pricing.DoubleCliqueGramInputRegisters
import Multiflow.Complexity.Registers.DoubleCliqueGridPeelingBits
import Multiflow.Complexity.Registers.DoubleCliqueRecursiveScalarInput
import Multiflow.Complexity.Rounding.DoubleCliqueRepairCacheInput
import Multiflow.Complexity.Rounding.DoubleCliqueSignInputStates
import Multiflow.Complexity.Rounding.DoubleCliqueRepairGuardBits
import Multiflow.Complexity.Registers.DoubleCliqueGridPathReadBits
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
import Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
import Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
import Multiflow.Complexity.Registers.DoubleCliqueStreamInputRegisters
import Multiflow.Optimization.SupportReduction.DoubleCliqueConeInputRegisters

/-! Choose a polynomial before reading the capacities. The individual
routines can use different precisions; the theorem bounds them all on
the original input, including calls made after the capacities are doubled. -/
namespace Karzanov.DoubleClique.RoundedRunBounds
open GeneratorRootBits RecursiveInputRegisters
open InputPolynomial (input numdenWidth)
variable {n m : ℕ} {G : Network n m}

/-- The existential budgets are the uniform bounds within each routine.
They allow the more precise component theorems to keep their own estimates. -/
structure Stages (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop where
  outer : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ a ∈ ProjectionSearchBits.sites hn hm t, ProjectionInputBits.RoundRegisters hn hm t a w
  support : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    SupportExecution.physicalRegisters hn hm t w
  stream : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    StreamInputRegisters.Registers hn hm t w
  pivots : ∀ (t : Fin G.nE → ℕ) (even : InnerEuler G t) (x : ℚ),
    (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ConeInputRegisters.atCertificate hn hm t even x → numdenWidth x≤W
  pathGrid : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ a ∈ ProjectionSearchBits.sites hn hm t,
      GridPathReadBits.Registers hn hm (ProjectionQueryBits.queryAt t a.rays) w
  gram : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    GramInputRegisters.Certificate hn hm t w ∧ (∀ even : InnerEuler G t, GramInputRegisters.Frame hn hm t even w)
  repair : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    RepairInputRegisters.Registers hn hm t w
  guard : ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ q∈(PhysicalRepairExecutionWork.run hn hm t).val.queries,
      let E := CompactTightSystem.rowCount G
      let d := CompactTightSystem.colCount G
      let Q := RepairSchedule.precision E d 2
      RepairGuardBits.Registers (RepairWithAuxiliary.base E q) (RepairWithAuxiliary.tolerance E d Q) W
  peel : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ a ∈ ProjectionSearchBits.sites hn hm t, ∀ i,
      GridPeelingBits.Registers G (GridPeelingBits.axisInput hn hm (ProjectionQueryBits.queryAt t a.rays) i) w
  cache : ∃ w≤W, ∀ f : Island.Pinned G,
    RepairCacheInput.Registers (RepairNewtonBits.signCells (SparseCoefficients.compact hn f).cells) w
  signs : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    SignInputStates.Registers hn hm t w
  seed : ∃ w≤W, RecursiveScalarInput.SeedRegisters G w
  recursion : ∃ w≤W, ∀ x : RootCall,
    (x ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      x ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
    ∀ {frame}, FrameHistory x frame → ∀ {a b : ℕ} {H : Network a b} {d},
      RootProbe frame H d →
        (∀ v : ℚ, NewtonRead H d v → v.num.natAbs.size≤w ∧ v.den.size≤w) ∧
        RecursiveScalarInput.SeedRegisters H w ∧ ∃ ha hb, ScalarReadRegisters.Registers (G:=H) ha hb d w

  schedule : ∃ w≤W,
    (∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      ∀ v∈ProjectionSearchBits.sites hn hm t,
        RecursiveScalarInput.ScheduleRegisters G (ProjectionQueryBits.queryAt t v.rays) w) ∧
    ∀ root : RootCall,
      (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
        root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
      ∀ {frame}, FrameHistory root frame → ∀ {a b : ℕ} {H : Network a b} {d},
        RootProbe frame H d → RecursiveScalarInput.ScheduleRegisters H d w

  label : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ v∈ProjectionSearchBits.sites hn hm t,
      OriginalScalarRead.Registers hn hm (ProjectionQueryBits.queryAt t v.rays) w
  correction : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    SignCorrectionTrace.Registers hn hm t w

  resetWrites : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    RepairResetWrites.Registers hn hm t w

  selection : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    SignSelectionReads.Registers hn hm t w

  anchor : ∃ w≤W, ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    SignedAnchorInput.Registers hn hm t w

  road : ∃ w≤W, RoadPriceVisits.FromOriginal hn hm G c w
  canonical : ∃ w≤W, CanonicalPriceVisits.FromOriginal hn hm G c w
  scalesAndSlacks : ∃ w≤W, ProjectionIntermediateReads.FromOriginal hn hm G c w
  candidates : ∀ t : Fin G.nE → ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ a ∈ ProjectionSearchBits.sites hn hm t,
      RoundedActualReads.Scan (ProjectionQueryBits.queryAt t a.rays) hn hm W
        (RawPriceProjection.direction t a.rays)

theorem Stages.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {U W : ℕ}
    (h : Stages hn hm G c U) (le : U≤W) : Stages hn hm G c W := by
  obtain ⟨o,ho,outer⟩ := h.outer
  obtain ⟨b,hb,support⟩ := h.support
  obtain ⟨s,hs,stream⟩ := h.stream
  obtain ⟨p,hp,pathGrid⟩ := h.pathGrid
  obtain ⟨g,hg,gram⟩ := h.gram
  obtain ⟨a,ha,repair⟩ := h.repair
  obtain ⟨e,he,peel⟩ := h.peel
  obtain ⟨c,hc,cache⟩ := h.cache
  obtain ⟨n,hn,signs⟩ := h.signs
  obtain ⟨v,hv,seed⟩ := h.seed
  obtain ⟨r,hr,recursion⟩ := h.recursion
  obtain ⟨u,hu,schedule⟩ := h.schedule
  obtain ⟨l,hl,label⟩ := h.label
  obtain ⟨f,hf,correction⟩ := h.correction
  obtain ⟨w_resetWrites,le_resetWrites,v_resetWrites⟩ := h.resetWrites
  obtain ⟨w_selection,le_selection,v_selection⟩ := h.selection
  obtain ⟨w_anchor,le_anchor,v_anchor⟩ := h.anchor
  obtain ⟨w_road,le_road,v_road⟩ := h.road
  obtain ⟨wCanonical,hCanonical,canonical⟩ := h.canonical
  obtain ⟨wScales,hScales,scales⟩ := h.scalesAndSlacks
  exact ⟨⟨o,ho.trans le,outer⟩,⟨b,hb.trans le,support⟩,⟨s,hs.trans le,stream⟩,
    fun t even x mode read => (h.pivots t even x mode read).trans le,
    ⟨p,hp.trans le,pathGrid⟩,⟨g,hg.trans le,gram⟩,⟨a,ha.trans le,repair⟩,
    fun t mode q hit => (h.guard t mode q hit).mono le,
    ⟨e,he.trans le,peel⟩,⟨c,hc.trans le,cache⟩,⟨n,hn.trans le,signs⟩,
    ⟨v,hv.trans le,seed⟩,⟨r,hr.trans le,recursion⟩,⟨u,hu.trans le,schedule⟩,
    ⟨l,hl.trans le,label⟩,⟨f,hf.trans le,correction⟩,
    ⟨w_resetWrites,le_resetWrites.trans le,v_resetWrites⟩,
    ⟨w_selection,le_selection.trans le,v_selection⟩,
    ⟨w_anchor,le_anchor.trans le,v_anchor⟩,
    ⟨w_road,le_road.trans le,v_road⟩,⟨wCanonical,hCanonical.trans le,canonical⟩,
    ⟨wScales,hScales.trans le,scales⟩,
    fun t mode a hit => RoundedActualReads.Scan.mono (h.candidates t mode a hit) le⟩

private theorem part {x : ℕ} {xs : List ℕ} (mem : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Nat.le_add_right ..
    · exact (ih tail).trans (Nat.le_add_left ..)

private theorem budget {C k S : ℕ} {bounds : List (ℕ × ℕ)} (pos : 0<S) (mem : (C,k)∈bounds) :
    C*S^k ≤ (bounds.map Prod.fst).sum*S^(bounds.map Prod.snd).sum := by
  exact Nat.mul_le_mul (part (List.mem_map.mpr ⟨_,mem,rfl⟩))
    (Nat.pow_le_pow_right pos (part (List.mem_map.mpr ⟨_,mem,rfl⟩)))

set_option maxHeartbeats 1200000 in
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      Stages hn hm G c (C*(input G c)^k) := by
  obtain ⟨A,i,outer⟩ := ProjectionInputBits.outer_search_polynomial
  obtain ⟨B,j,support⟩ := SupportExecution.physical_call_bits
  obtain ⟨D,l,stream⟩ := StreamInputRegisters.both
  obtain ⟨E,r,pivots⟩ := ConeInputRegisters.original_pivots
  obtain ⟨F,s,recursion⟩ := RecursiveScalarInput.original_query_with_seed
  obtain ⟨M,v,grid⟩ := GridPathReadBits.both
  obtain ⟨L,t₀,gram⟩ := GramInputRegisters.both
  obtain ⟨R,t₁,repair⟩ := RepairInputRegisters.both
  obtain ⟨P,a,peel⟩ := GridPeelingBits.outer_grid_polynomial
  obtain ⟨T,b₀,cache⟩ := RepairCacheInput.physical
  obtain ⟨U,d₀,signs⟩ := SignInputStates.both
  obtain ⟨V,e₀,schedule⟩ := RecursiveScalarInput.original_schedule_parameters
  obtain ⟨X,f₀,label⟩ := OriginalScalarRead.both
  obtain ⟨Y,g₀,correction⟩ := SignCorrectionTrace.both
  obtain ⟨R₁,k₁,resetWrites⟩ := RepairResetWrites.both
  obtain ⟨U₁,k₂,selection⟩ := SignSelectionReads.both
  obtain ⟨A₁,k₃,anchor⟩ := SignedAnchorInput.both
  obtain ⟨C₄,k₄,road⟩ := RoadPriceVisits.original_lengths
  obtain ⟨C₅,k₅,canonical⟩ := CanonicalPriceVisits.original_lengths
  obtain ⟨C₆,k₆,scales⟩ := ProjectionIntermediateReads.original
  obtain ⟨C₇,k₇,candidates⟩ := RoundedActualReads.original
  let ps := [(A,i),(B,j),(D,l),(E,r),(F,s),(M,v),(L,t₀),(R,t₁),(8000000000,5),(P,a),(T,b₀),(U,d₀),(500,2),(V,e₀),(X,f₀),(Y,g₀),(R₁,k₁),(U₁,k₂),(A₁,k₃),(C₄,k₄),(C₅,k₅),(C₆,k₆),(C₇,k₇)]
  refine ⟨(ps.map Prod.fst).sum,(ps.map Prod.snd).sum,?_⟩
  intro n m hn hm G c
  let S := input G c
  have pos : 0<S := by dsimp only [S,input]; omega
  have fit {u v : ℕ} (h : (u,v)∈ps) := budget (S:=S) pos h
  have o := outer hn hm G c
  have b := support hn hm G c
  have d := stream hn hm G c
  have g := grid hn hm G c
  have mat := gram hn hm G c
  have rep := repair hn hm c
  have peeled := peel hn hm G c
  have states := signs hn hm c
  have labels := label hn hm G c
  have corrections := correction hn hm c
  refine ⟨⟨_,fit (u:=A) (v:=i) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=B) (v:=j) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=D) (v:=l) (by simp [ps]),?_⟩,?_,
    ⟨_,fit (u:=M) (v:=v) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=L) (v:=t₀) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=R) (v:=t₁) (by simp [ps]),?_⟩,?_,
    ⟨_,fit (u:=P) (v:=a) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=T) (v:=b₀) (by simp [ps]),cache hn G c⟩,
    ⟨_,fit (u:=U) (v:=d₀) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=500) (v:=2) (by simp [ps]),RecursiveScalarInput.original_seed_lengths G c⟩,
    ⟨_,fit (u:=F) (v:=s) (by simp [ps]),recursion hn hm G c⟩,
    ⟨_,fit (u:=V) (v:=e₀) (by simp [ps]),schedule hn hm G c⟩,
    ⟨_,fit (u:=X) (v:=f₀) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=Y) (v:=g₀) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=R₁) (v:=k₁) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=U₁) (v:=k₂) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=A₁) (v:=k₃) (by simp [ps]),?_⟩,
    ⟨_,fit (u:=C₄) (v:=k₄) (by simp [ps]),road hn hm G c⟩,
    ⟨_,fit (u:=C₅) (v:=k₅) (by simp [ps]),canonical hn hm G c⟩,
    ⟨_,fit (u:=C₆) (v:=k₆) (by simp [ps]),scales hn hm G c⟩,
    fun t mode a hit => RoundedActualReads.Scan.mono (candidates hn hm G c t mode a hit)
      (fit (u:=C₇) (v:=k₇) (by simp [ps]))⟩
  · rintro _ (rfl|rfl)
    · exact o.1
    · exact o.2
  · rintro _ (rfl|rfl)
    · exact b.1
    · exact b.2.1
  · rintro _ (rfl|rfl)
    · exact d.1
    · exact d.2
  · intro t even x mode read
    exact (pivots G hn hm c t even x mode read).trans (fit (u:=E) (v:=r) (by simp [ps]))
  · rintro _ (rfl|rfl)
    · exact g.1
    · exact g.2
  · rintro _ (rfl|rfl)
    · exact ⟨mat.1,mat.2.2.1⟩
    · exact ⟨mat.2.1,mat.2.2.2⟩
  · rintro _ (rfl|rfl)
    · exact rep.1
    · exact rep.2
  · have room := fit (u:=8000000000) (v:=5) (by simp [ps])
    intro t mode q hq
    rcases mode with eq | eq <;> subst t
    · exact (RepairGuardBits.reached hn hm c q hq).mono
        ((Nat.mul_le_mul_right (S^5) (by decide : 250000000≤8000000000)).trans room)
    · exact (RepairGuardBits.reached_general hn hm G c q hq).mono room
  · rintro _ (rfl|rfl)
    · exact peeled.1
    · exact peeled.2
  · rintro _ (rfl|rfl)
    · exact states.1
    · exact states.2
  · rintro _ (rfl|rfl)
    · exact labels.1
    · exact labels.2
  · rintro _ (rfl|rfl)
    · exact corrections.1
    · exact corrections.2
  · have vals := resetWrites hn hm c
    rintro _ (rfl|rfl)
    · exact vals.1
    · exact vals.2
  · have vals := selection hn hm c
    rintro _ (rfl|rfl)
    · exact vals.1
    · exact vals.2
  · have vals := anchor hn hm G c
    rintro _ (rfl|rfl)
    · exact vals.1
    · exact vals.2

end Karzanov.DoubleClique.RoundedRunBounds
