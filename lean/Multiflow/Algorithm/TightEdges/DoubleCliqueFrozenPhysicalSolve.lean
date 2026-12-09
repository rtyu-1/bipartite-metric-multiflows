import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIncidentCatalog
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenCompactSolve
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenOwners
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIndexedReports

/-! On a normalized connected nontrivial frozen cut, compute all local
reports and sew them into half-unit rows on the original physical graph. -/
namespace Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
open CutParity GeneratorAssembly
variable {n m : Nat} {B : Instance n m} {U : Component B.G B.c} {fallback : Terminal n m}

private def localReport (hn : 0<n) (hm : 0<m) (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → LocalReports.HasOwner P.graph P.caps) :
    AlgorithmArithmeticSparse.Work (LocalReports.Checked P.graph P.caps) := by
  rcases P with ⟨p,q,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    exact CompactEdges.center hn hm P.caps P.unit P.innerEuler
      (P.center_saturates (pinned_minmax B.G hn hm) rfl) (owned h)
  | midpoint a d h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a d h,l,active⟩
    exact CompactEdges.midpoint P.graph P.caps P.unit P.innerEuler

/-- The compact solver consumes a single materialized table for this island. -/
def indexedReport (hn : 0<n) (hm : 0<m) (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → LocalReports.HasOwner P.graph P.caps) :
    AlgorithmArithmeticSparse.Work (LocalReports.Checked P.graph P.caps) × ℕ := by
  rcases P with ⟨p,q,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    exact (LocalNetworkIndex.centerOn hn hm I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler
      (P.center_saturates (pinned_minmax B.G hn hm) rfl) (owned h),I.setupOps)
  | midpoint a d h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a d h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    exact (LocalNetworkIndex.midpointOn I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler,I.setupOps)

theorem indexedReport_spec (hn : 0<n) (hm : 0<m) (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → LocalReports.HasOwner P.graph P.caps) :
    (indexedReport hn hm P owned).1=localReport hn hm P owned ∧
      (indexedReport hn hm P owned).2≤64*(1+B.G.nV+B.G.nE)^2 := by
  rcases P with ⟨p,q,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    exact ⟨LocalNetworkIndex.centerOn_eq hn hm I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler
      (P.center_saturates (pinned_minmax B.G hn hm) rfl) (owned h),I.setupBound⟩
  | midpoint a d h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a d h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    exact ⟨LocalNetworkIndex.midpointOn_eq I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler,I.setupBound⟩

/-- Scalar queries actually evaluated by the structural branch. -/
structure Report (B : Instance n m) where
  paths : {ps : Counts B.G // Optimal B.G B.c (interpret 2 ps)}
  edgeOps : Nat
  siteOps : Nat
  localOps : Nat
  portProbes : Nat
  parseOps : Nat
  walkOps : Nat
  fragmentOps : Nat
  setupOps : Nat
  indexOps : Nat
  indexBound : indexOps≤64*(1+B.G.nV+B.G.nE)^2
  setupBound : setupOps≤128*B.G.nE*(1+B.G.nV+B.G.nE)^2
  fragmentBound : fragmentOps≤WalkTrace.fragmentLimit B.G
  walkBound : walkOps≤WalkTrace.walkLimit B.G
  parseBound : parseOps≤B.G.nV+(4*B.G.nE)*(18*(B.G.nV+1)^2)
  readerBound : portProbes≤16*B.G.nE^2 ∧ parseOps≤73*(2+B.G.nV+B.G.nE)^3

/-- No local solutions are inputs: classify each physical component, solve
the selected integral small-part problem and join the returned rows. -/
def measured (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c) :
    Report B := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let fallback : Terminal n m := .inl ⟨0,pn⟩
  let catalog := prepareIncident B pn pm connected nonempty fallback
  let blocks := catalog.get
  let T := fun U => (blocks U).specification
  have owned (U) (center : ∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) :
      LocalReports.HasOwner (blocks U).graph (blocks U).caps := by
    have canonical := center_owner B normal connected nonempty hn hm nd T U center
    simp only [LocalReports.HasOwner,LocalReports.Tight,LocalReports.redMass,LocalReports.blueMass,
      terminal_degree]
    exact canonical
  let results (U) := indexedReport pn pm (blocks U) (owned U)
  let run := collectWithSetup B pn pm fallback catalog results nd
  have setup : run.2≤128*B.G.nE*(1+B.G.nV+B.G.nE)^2 := by
    simp only [run,collectWithSetup,Vector.getElem_ofFn,Fin.eta]
    have fees (i : Fin catalog.index.ids.length) := (indexedReport_spec pn pm (blocks (catalog.index.equiv i)) (owned _)).2
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fees i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    have amount := Nat.mul_le_mul_right (64*(1+B.G.nV+B.G.nE)^2) (CompactEdges.catalog_count_edges catalog normal)
    exact total.trans (amount.trans_eq (by ring))
  let localRun := run.1
  exact ⟨localRun.value.paths,catalog.edgeOps,catalog.siteOps,localRun.ops,
    localRun.value.portProbes,localRun.value.parseOps,localRun.value.walkOps,localRun.value.fragmentOps,
    run.2,catalog.indexOps+localRun.value.inputOps,by
      have a := catalog.indexBound
      have b := localRun.value.inputBound
      omega,setup,localRun.value.fragmentBound,localRun.value.walkBound,localRun.value.parseBound,localRun.value.bounded⟩

def solve (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c) :
    {ps : Counts B.G // Optimal B.G B.c (interpret 2 ps)} :=
  (measured B normal connected nonempty hn hm nd).paths

end Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
