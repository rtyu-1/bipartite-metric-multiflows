import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOpeningExecution
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
import Multiflow.Complexity.Rounding.DoubleCliqueSignExecutionSpine
import Multiflow.Complexity.Registers.DoubleCliqueDenseColumnExecution
import Multiflow.Complexity.Registers.DoubleCliqueEliminationInputBounds
import Multiflow.Complexity.Registers.DoubleCliqueGridAttemptInputBounds
import Multiflow.Complexity.Rounding.DoubleCliqueRepairLoopExecution
import Multiflow.Complexity.Pricing.DoubleCliqueScalarSetupExecution
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFallbackExecution
import Multiflow.Complexity.Rounding.DoubleCliqueSupportSearchExecution
import Multiflow.Complexity.Rounding.DoubleCliqueCompactPivotExecution
import Multiflow.Optimization.FlowRecovery.DoubleCliqueMovingPoolInputs
import Multiflow.Complexity.Pricing.DoubleCliqueReaderInputExecution
import Multiflow.Complexity.Rounding.DoubleCliqueMultiplierControlExecution
import Multiflow.Complexity.Rounding.DoubleCliqueSignPeakExecution

/-! Give the two capacity modes, recursive graphs and their caller the
same polynomial in the original input. The obligations below use the
physical search, sign, grid and recursive visit records. -/
namespace Multiflow.DoubleClique.RoundedExecutionBounds
open InputPolynomial GeneratorRootBits Island
open RoundedMixed.FrameVisits
open private part from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds
variable {n m : ℕ} {G : Network n m}

private def parameters (ps : List (ℕ × ℕ)) := ((ps.map Prod.fst).sum,(ps.map Prod.snd).sum)

private theorem term {p : ℕ × ℕ} {ps : List (ℕ × ℕ)} (h : p∈ps) (S : ℕ) (pos : 0<S) :
    p.1*S^p.2 ≤ (parameters ps).1*S^(parameters ps).2 :=
  Nat.mul_le_mul (part (List.mem_map_of_mem h))
    (Nat.pow_le_pow_right pos (part (List.mem_map_of_mem h)))

private abbrev doubled (c : Fin G.nE → ℕ) := StrongSparseSpectrum.doubledTable (G:=G) c

structure CapacityMode (hn : 0<n) (hm : 0<m) (t : Fin G.nE→ℕ) (W : ℕ) : Prop where
  opening : ∃ b≤W, ∀ a∈RoundedOracleVisits.measuredSites hn hm t, RoundedOpeningExecution.Visit hn hm t a b
  pathInputs : ∃ b≤W, ∀ a∈RoundedOracleVisits.measuredSites hn hm t,
    MovingPoolInputs.Inputs hn hm (ProjectionQueryBits.queryAt t a.rays) b
  setup : ∃ b≤W, ∀ a∈RoundedOracleVisits.measuredSites hn hm t,
    ScalarSetupExecution.Endpoint G (ProjectionQueryBits.queryAt t a.rays) b
  signs : ∃ b≤W, SignExecutionSpine.Reads hn hm t b
  multiplierControl : ∀ a∈RoundedOracleVisits.measuredSites hn hm t,
    ∀ op∈MultiplierControlExecution.events G (ProjectionQueryBits.queryAt t a.rays), ∀ z∈op.registers, z.size≤W
  peaks : ∃ b≤W, SignPeakExecution.AtInput hn hm t b
  reader : ∃ b≤W, ReaderExecution.AtInput hn hm t b
  trial : ∃ b≤W, SignExecutionSpine.TrialReads hn hm t b
  searches : ∃ b≤W, SupportSearchExecution.AtInput hn hm t b
  supportPivots : ∃ b≤W, CompactPivotExecution.Physical hn hm t b
  fallback : ∃ b≤W, ∀ even : InnerEuler G t, RoundedFallbackExecution.Checked hn hm t even b
  repairs : ∀ q∈RepairLoopExecution.writes hn hm t, numdenWidth q≤W
  gram : ∃ b≤W, DenseColumnExecution.Certificate hn hm t b ∧
    ∀ even : InnerEuler G t, DenseColumnExecution.Frame hn hm t even b
  elimination : ∃ b≤W, EliminationExecution.Checked (EliminationExecution.certificateMatrix hn hm t) b ∧
    ∀ even : InnerEuler G t, EliminationExecution.Checked (EliminationExecution.frameMatrix hn hm t even) b
  grid : ∀ op∈GridAttemptExecution.certificateEvents hn hm t, ∀ z∈op.registers, z.size≤W
  cone : ∀ even : InnerEuler G t, ∀ q, ConeInputRegisters.atCertificate hn hm t even q → numdenWidth q≤W

structure Input (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (centers : MixedSharp.Classification) (W : ℕ) : Prop where
  stages : RoundedRunBounds.Stages hn hm G c W
  modes : ∀ t : Fin G.nE→ℕ, (t=c ∨ t=doubled c) → CapacityMode hn hm t W
  recursiveSetup : ∃ b≤W, ∀ root : RootCall, (root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
    root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
    ∀ {frame : RootCall}, RecursiveInputRegisters.FrameHistory root frame → ∀ {a h : ℕ} {H : Network a h} {d},
      RecursiveInputRegisters.RootProbe frame H d → ScalarSetupExecution.Endpoint H d b
  recursion : ∃ b≤W,
    (∀ root∈generalCalls hn hm G c, AllFrames (@centers) root b) ∧
    ∀ (even : InnerEuler G c) (root : RootCall),
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c) → AllFrames (@centers) root b

private theorem widen {P : ℕ→Prop} {u w : ℕ} (le : u≤w) (small : ∃ b≤u, P b) :
    ∃ b≤w, P b := by
  obtain ⟨b,h,v⟩ := small
  exact ⟨b,h.trans le,v⟩

theorem CapacityMode.mono {hn : 0<n} {hm : 0<m} {t : Fin G.nE→ℕ} {u w : ℕ}
    (h : CapacityMode hn hm t u) (le : u≤w) : CapacityMode hn hm t w where
  opening := widen le h.opening
  pathInputs := widen le h.pathInputs
  setup := widen le h.setup
  signs := widen le h.signs
  multiplierControl := fun a ha o ho z hz => (h.multiplierControl a ha o ho z hz).trans le
  peaks := widen le h.peaks
  reader := widen le h.reader
  trial := widen le h.trial
  searches := widen le h.searches
  supportPivots := widen le h.supportPivots
  fallback := widen le h.fallback
  repairs := fun z hz => (h.repairs z hz).trans le
  gram := widen le h.gram
  elimination := widen le h.elimination
  grid := fun o ho z hz => (h.grid o ho z hz).trans le
  cone := fun even z hz => (h.cone even z hz).trans le

theorem Input.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE→ℕ}
    {centers : MixedSharp.Classification} {u w : ℕ} (h : Input hn hm G c (@centers) u) (le : u≤w) :
    Input hn hm G c (@centers) w where
  stages := h.stages.mono le
  modes := fun t mode => (h.modes t mode).mono le
  recursiveSetup := widen le h.recursiveSetup
  recursion := widen le h.recursion

theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
      (centers : MixedSharp.Classification), Input hn hm G c (@centers) (C*(input G c)^k) := by
  obtain ⟨a,i,st⟩ := RoundedRunBounds.original
  obtain ⟨b,j,op⟩ := RoundedOpeningExecution.original
  obtain ⟨d,l,re⟩ := RepairLoopExecution.original
  obtain ⟨e,u,gr⟩ := DenseColumnExecution.original
  obtain ⟨h,v,el⟩ := EliminationExecution.original
  obtain ⟨r,z,rec⟩ := original_recursive_pricing
  obtain ⟨Cf,kf,fallback⟩ := RoundedFallbackExecution.original
  obtain ⟨Cr,kr,pathInputs⟩ := MovingPoolInputs.original
  obtain ⟨Cp,kp,setup⟩ := ScalarSetupExecution.original
  obtain ⟨Cs,ks,search⟩ := SupportSearchExecution.physical
  obtain ⟨Ct,kt,trial⟩ := SignExecutionSpine.trial_polynomial
  obtain ⟨Cv,kv,pivot⟩ := CompactPivotExecution.original
  obtain ⟨Cq,kq,reader⟩ := ReaderExecution.original
  obtain ⟨Cx,kx,peak⟩ := SignPeakExecution.original
  let ps : List (ℕ×ℕ) := [(a,i),(b,j),(d,l),(e,u),(h,v),(r,z),(22000,4),
    (Cf,kf),(Cr,kr),(Cp,kp),(Cs,ks),(Ct,kt),(Cv,kv),(Cq,kq),(Cx,kx),(2*a+2,i)]
  refine ⟨(parameters ps).1,(parameters ps).2,?_⟩
  intro n m hn hm G c centers
  let S := input G c
  let W := (parameters ps).1*S^(parameters ps).2
  have pos : 0<S := by unfold S input; omega
  have room (x k : ℕ) (inside : (x,k)∈ps) : x*S^k≤W := term inside S pos
  have live := st hn hm G c
  have bound : a*S^i≤W := room a i (by simp [ps])
  change Input hn hm G c (@centers) W
  refine ⟨live.mono bound,?_,⟨Cp*S^kp,room Cp kp (by simp [ps]),(setup hn hm G c).2⟩,⟨r*S^z,room r z (by simp [ps]),rec hn hm G c (@centers)⟩⟩
  intro t mode
  have graphSize : 2+G.nV+G.nE ≤ S := Nat.le_add_right .. 
  have controlRoom : 2*(a*S^i)+2≤W := by
    apply le_trans _ (room (2*a+2) i (by simp [ps]))
    have power := pow_pos pos i
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have pivotMode : CompactPivotExecution.Physical hn hm t (Cv*S^kv) := by
    rcases mode with rfl|rfl
    · exact (pivot hn hm G _).1
    · exact (pivot hn hm G c).2
  refine ⟨⟨b*S^j,room b j (by simp [ps]),op hn hm G c t mode⟩,
    ⟨Cr*S^kr,room Cr kr (by simp [ps]),fun x _ => pathInputs hn hm G c t x⟩,
    ⟨Cp*S^kp,room Cp kp (by simp [ps]),fun x hx =>
      (setup hn hm G c).1 t mode x (RoundedOracleVisits.sites_eq hn hm t ▸ hx)⟩,
    ⟨a*S^i,bound,SignExecutionSpine.reads_of_stages hn hm c t live mode⟩,
    fun x hx op ho z hz => (MultiplierControlExecution.outer live t mode x
      (RoundedOracleVisits.sites_eq hn hm t ▸ hx) op ho z hz).trans controlRoom,
    ⟨Cx*S^kx,room Cx kx (by simp [ps]),peak hn hm G c t mode⟩,
    ⟨Cq*S^kq,room Cq kq (by simp [ps]),reader hn hm G c t mode⟩,
    ⟨Ct*(2+G.nV+G.nE)^kt,(Nat.mul_le_mul_left Ct (Nat.pow_le_pow_left graphSize kt)).trans
      (room Ct kt (by simp [ps])),trial hn hm G t⟩,
    ⟨Cs*S^ks,room Cs ks (by simp [ps]),search hn hm G c t mode⟩,
    ⟨Cv*S^kv,room Cv kv (by simp [ps]),pivotMode⟩,
    ⟨Cf*S^kf,room Cf kf (by simp [ps]),fallback hn hm G c t mode⟩,
    fun q hit => (re hn hm c t mode q hit).trans (room d l (by simp [ps])),
    ⟨e*S^u,room e u (by simp [ps]),gr hn hm G c t mode⟩,
    ⟨h*S^v,room h v (by simp [ps]),el hn hm G c t mode⟩,
    fun p hp s hs => (GridAttemptExecution.both_inputs hn hm G c t mode p hp s hs).trans
      (room 22000 4 (by simp [ps])),
    fun even q hq => (live.pivots t even q mode hq).trans bound⟩

end Multiflow.DoubleClique.RoundedExecutionBounds
