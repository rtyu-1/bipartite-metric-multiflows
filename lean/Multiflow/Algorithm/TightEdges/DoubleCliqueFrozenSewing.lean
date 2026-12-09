import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenProfile
import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblySewing
import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblyAtoms

/-! Sewing the physically indexed component paths supplied on a frozen cut.
The output below is the stock read from the constructed journeys. -/
namespace Multiflow.DoubleClique.Island.Frozen

open scoped Classical
open CutParity CutParity.Recovery LocalStocks PortGeometry RealSewing
namespace BalancedCut

variable {n m : ℕ} (B : BalancedCut n m) (dual : PinnedDuality B.G)

theorem good (e : Fin B.G.nE) (he : pricedSleeve B.c e = true) :
    IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e := by
  have h := (B.edges e).mp ((marked_iff B e).mp he)
  exact ⟨h.1,h.2.2⟩

theorem complete (e : Fin B.G.nE) (pos : 0 < B.c e)
    (ord : IsOrdinaryEdge B.G e) (paid : 0 < cutLength B.c e) : pricedSleeve B.c e = true :=
  (marked_iff B e).mpr ((B.edges e).mpr ⟨ord,pos,paid⟩)

variable (D : LocalStocks B.G B.c)

include dual in
theorem crossings : D.HasCrossings (pricedSleeve B.c) := by
  obtain ⟨F,opt,half,_⟩ := B.witness
  intro a
  let u := D.port a.val
  obtain ⟨ordinary,positive⟩ := good B u.edge a.property
  obtain ⟨red,blue⟩ := half u.edge ((B.marked_iff u.edge).1 a.property)
  have traffic : 0 < tagColorLoad F u.edge (fun r => terminalBlue r.src) u.blue := by
    cases h : u.blue <;> norm_num [red,blue]
  exact sleeve_crossing_of_load B.c dual (IsOrdinaryEdge B.G)
    (fun f hf e h => ⟨B.core f hf _ h.1,B.core f hf _ h.2⟩) opt ordinary positive u.joins traffic

variable (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass B.c (D.islandSegment r))

noncomputable def links : D.TerminalLinks (sleeve := pricedSleeve B.c) classify := by
  intro i missing
  let arm := (D.bankSegment i).last
  exact D.terminal_bank_step classify i dual (portWitness B dual arm)
    (arm.terminal_of_unmarked missing).choose_spec

include dual classify

/-- Sew real local profiles and retain their actual red edge loads. -/
theorem from_real (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ)
    (sat : D.Saturated (pricedSleeve B.c) x) :
    ∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e := by
  let M := D.matchAll _ _ (good B) sat
  obtain ⟨S,opt,loads⟩ := D.original_sewn_stock M classify (crossings B dual D) D.priced_complete dual
    (portWitness B dual) (links B dual D classify) sat (complete B) nd B.core
  refine ⟨S,opt,fun e he => ?_⟩
  simpa only [B.one,Nat.cast_one,one_mul] using loads e ((marked_iff B e).mpr he)

end BalancedCut

variable {n m : ℕ} (B : Instance n m) (dual : PinnedDuality B.G)

private theorem good (e : Fin B.G.nE) (he : pricedSleeve B.c e = true) :
    IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e :=
  B.balanced.good e he

private theorem complete (e : Fin B.G.nE) (pos : 0 < B.c e)
    (ord : IsOrdinaryEdge B.G e) (paid : 0 < cutLength B.c e) : pricedSleeve B.c e = true :=
  B.balanced.complete e pos ord paid

variable (D : LocalStocks B.G B.c)

include dual in
private theorem crossings : D.HasCrossings (pricedSleeve B.c) :=
  B.balanced.crossings dual D

variable (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass B.c (D.islandSegment r))

private noncomputable def links : D.TerminalLinks (sleeve := pricedSleeve B.c) classify :=
  B.balanced.links dual D classify

variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))

local notation "matched" => D.atomicMatching (good := good B) atom sat
local notation "crossed" => crossings B dual D
local notation "entered" => D.center_entrances matched classify crossed D.priced_complete
local notation "joined" => D.physicalAssembly matched classify crossed dual (portWitness B dual)
  (links B dual D classify) entered

/-- Construct the parent stock from local unit records by matching atoms
at the two physical ports of each edge and following the matched journeys.
No parent grid witness enters this definition. -/
noncomputable def sew : Stock B.G := routeStock (joined).journeys

/-- The constructed stock obeys each original edge capacity, attains the
original maximum, and every path weight is a multiple of one half. -/
theorem sew_correct (nd : NoSleeves.NoDirect B.c) :
    Optimal B.G B.c (sew B dual D classify atom sat) ∧ OnGrid 2 (sew B dual D classify atom sat) := by
  obtain ⟨scale,admissible,_⟩ := all_minimizers_price B.c dual
  have bounds := D.assembled_bounds matched classify crossed D.priced_complete dual
    (portWitness B dual) (links B dual D classify) sat (complete B) nd
  exact ⟨((joined).optimal scale B.c admissible (fun e => (bounds e).1) (fun e => (bounds e).2)).1,
    D.physicalAssembly_onGrid matched atom (D.atomicMatching_traffic (good := good B) atom sat)
      classify crossed dual (portWitness B dual) (links B dual D classify) entered⟩

include dual classify

/-- Integer component stocks need not be supplied with unit weights; their
path copies can be expanded at the same physical ports before sewing. -/
theorem from_integral (nd : NoSleeves.NoDirect B.c) (grid : ∀ U, OnGrid 1 (D.stock U))
    (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2)) : GridOpt B.G B.c 2 := by
  obtain ⟨E,atoms,feas,classified⟩ := D.atomize grid sat classify
  exact ⟨_,sew_correct B dual E (fun r _ => classified r) atoms feas nd⟩

/-- Sew real local profiles and retain their actual red edge loads. -/
theorem from_real (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ)
    (sat : D.Saturated (pricedSleeve B.c) x) :
    ∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e :=
  B.balanced.from_real dual D classify nd x sat

/-- Every simultaneously routable share is fixed on this cut. -/
theorem real_rigid (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ)
    (sat : D.Saturated (pricedSleeve B.c) x) :
    ∀ e ∈ B.cut, x e = 1/2 := by
  obtain ⟨S,opt,loads⟩ := from_real B dual D classify nd x sat
  intro e member
  exact (loads e member).symm.trans (B.frozen.2.1 S opt e member).1

end Multiflow.DoubleClique.Island.Frozen
