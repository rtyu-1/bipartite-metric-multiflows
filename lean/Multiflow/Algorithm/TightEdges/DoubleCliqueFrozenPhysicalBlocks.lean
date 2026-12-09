import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIndexedInput
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenDirectBanks
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSiteQuery
import Multiflow.Existence.Splitting.DoubleCliqueLoopRelabel

/-! Build the physical network of each frozen island from the computed
component table, a site query and shared maximizing edge pins. Changed
inactive copies are loops; moving those loops preserves the path checker. -/
namespace Multiflow.DoubleClique.Island.Frozen
open CutParity CutParity.Recovery PortGeometry GeneratorAssembly EdgePriceQuery
variable {n m : Nat} {B : Instance n m} {fallback : Terminal n m} {U : Component B.G B.c}

inductive PhysicalKind (B : Instance n m) (v : Fin B.G.nV) : Nat → Nat → Type
  | center (allCenter : ∀ f ∈ minimizers B.G B.c, f.val v=.center) : PhysicalKind B v n m
  | midpoint (a : Fin n) (d : Fin m) (realized : ∃ f∈minimizers B.G B.c, f.val v=.midpoint a d) :
      PhysicalKind B v 2 2

noncomputable def PhysicalKind.canonicalLabel {v p q} (k : PhysicalKind B v p q)
    (fallback : Terminal n m) : Fin B.G.nE → Bool → Terminal p q := by
  cases k with
  | center _ => exact centerLabel B.c (zeroComponent B.G B.c v) fallback
  | midpoint i j _ => exact pooledLabel B.c (zeroComponent B.G B.c v) i j

noncomputable def PhysicalKind.canonicalSite {v p q} (k : PhysicalKind B v p q) : Site p q := by
  cases k with
  | center _ => exact .center
  | midpoint i j _ => exact pooledSite B.c v i j

private theorem PhysicalKind.layout {v p q} (k : PhysicalKind B v p q) (fallback : Terminal n m) :
    Layout B v fallback (k.canonicalLabel fallback) k.canonicalSite := by
  cases k with
  | center h => exact .center h
  | midpoint i j h => exact .midpoint i j h

structure PhysicalBlock (B : Instance n m) (U : Component B.G B.c) (fallback : Terminal n m) where
  p : Nat
  q : Nat
  kind : PhysicalKind B U.minVertex p q
  label : Fin B.G.nE → Bool → Terminal p q
  active : ∀ a : Arm B.G (zeroComponent B.G B.c U.minVertex), label a.edge a.bit =
    kind.canonicalLabel fallback a.edge a.bit

namespace PhysicalBlock
open private packetReport from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenTranscript
open private acceptedIndex from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal
open WalkTrace (expanded_rows_capacity)

abbrev graph (P : PhysicalBlock B U fallback) := localNetwork B.G U.val P.label
abbrev caps (P : PhysicalBlock B U fallback) := localCap B.G B.c U.val P.label

noncomputable def specification (P : PhysicalBlock B U fallback) : Block B U fallback :=
  ⟨U.minVertex,U.minVertex_spec.1,U.minVertex_spec.2.symm,P.p,P.q,
    P.kind.canonicalLabel fallback,P.kind.canonicalSite,P.kind.layout fallback⟩

private theorem edge_cases {p q : Nat} {G : Network n m} {S : Finset (Fin G.nV)}
    (c : Fin G.nE → Nat) (a b : Fin G.nE → Bool → Terminal p q) (same : ∀ arm : Arm G S, a arm.edge arm.bit=b arm.edge arm.bit) :
    ∀ j, (localNetwork G S a).edge j=(localNetwork G S b).edge j ∨
      (localCap G c S a j=0 ∧ ((localNetwork G S a).edge j).1=((localNetwork G S a).edge j).2 ∧
      ((localNetwork G S b).edge j).1=((localNetwork G S b).edge j).2) := by
  intro j
  let z := (copyNumber G).symm j
  let e := z.1
  let u := (G.edge e).1
  let v := (G.edge e).2
  change ((vertexNumber G S p q) (endpoint G S (a e z.2) u),
      (vertexNumber G S p q) (endpoint G S (a e z.2) v)) = _ ∨ _
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · left
    change ((vertexNumber G S p q) (endpoint G S (a e z.2) u),_) =
      ((vertexNumber G S p q) (endpoint G S (b e z.2) u),(vertexNumber G S p q) (endpoint G S (b e z.2) v))
    simp [endpoint,hu,hv]
  · left
    have eq := same ⟨e,z.2,⟨u,hu⟩,v,hv,Or.inl (Prod.eta _)⟩
    change a e z.2=b e z.2 at eq
    rw [eq]
    rfl
  · left
    have eq := same ⟨e,z.2,⟨v,hv⟩,u,hu,Or.inr (Prod.eta _)⟩
    change a e z.2=b e z.2 at eq
    rw [eq]
    rfl
  · right
    refine ⟨?_,?_⟩
    · change (if u ∈ S ∨ v ∈ S then c e else 0)=0
      simp [hu,hv]
    change _ ∧ _
    constructor <;> change (vertexNumber G S p q) (endpoint G S _ u) =
      (vertexNumber G S p q) (endpoint G S _ v)
    all_goals simp [endpoint,hu,hv]

private theorem boundary_eq (P : PhysicalBlock B U fallback) (arm : Arm B.G U.val) :
    P.label arm.edge arm.bit = P.specification.label arm.edge arm.bit := by
  have h : ∀ a : Arm B.G (zeroComponent B.G B.c U.minVertex),
      P.label a.edge a.bit=P.specification.label a.edge a.bit := P.active
  have live : ∀ a : Arm B.G U.val, P.label a.edge a.bit=P.specification.label a.edge a.bit := U.minVertex_spec.2 ▸ h
  exact live arm

private theorem same_edges (P : PhysicalBlock B U fallback) : LoopRelabel.Equivalent P.graph.edge
    (localNetwork B.G U.val P.specification.label).edge := by
  intro j
  exact (edge_cases B.c P.label P.specification.label P.boundary_eq j).imp id And.right

theorem unit (P : PhysicalBlock B U fallback) (i : Fin P.graph.nE) : P.caps i≤1 := by
  simp only [caps,localCap]
  split
  · exact (B.one _).le
  · decide

theorem innerEuler (P : PhysicalBlock B U fallback) : InnerEuler P.graph P.caps :=
  doubled_local_innerEuler B.G B.c U.val P.label

/-- Inactive relocated loops carry zero capacity. Every bank degree
therefore has its original value, even when that value is zero. -/
theorem terminal_degree (P : PhysicalBlock B U fallback) (t : Terminal P.p P.q) :
    degree P.graph P.caps (P.graph.terminal t) =
      degree P.specification.graph P.specification.caps (P.specification.graph.terminal t) := by
  let T := P.specification
  change _ = degree (localNetwork B.G (zeroComponent B.G B.c U.minVertex) T.label)
    (localCap B.G B.c (zeroComponent B.G B.c U.minVertex) T.label)
    ((localNetwork B.G (zeroComponent B.G B.c U.minVertex) T.label).terminal t)
  rw [U.minVertex_spec.2]
  let H := localNetwork B.G U.val T.label
  change degree P.graph P.caps (P.graph.terminal t) = degree H P.caps (P.graph.terminal t)
  unfold degree
  apply Finset.sum_congr rfl
  intro e _
  rcases edge_cases B.c P.label T.label P.boundary_eq e with eq|⟨zero,_,_⟩
  · change P.graph.edge e=H.edge e at eq
    rw [eq]
  · change P.caps e=0 at zero
    simp [zero]

/-- A feasible canonical solution transports across the inactive loop
positions with identical original rows, weights and objective. -/
private theorem pull_stock (P : PhysicalBlock B U fallback) (F : Stock P.specification.graph)
    (ok : Feasible _ P.specification.caps F) :
    ∃ J : Stock P.graph, Feasible _ P.caps J ∧ value J = value F := by
  let T := P.specification
  let old := zeroComponent B.G B.c U.minVertex
  have move (S : Finset (Fin B.G.nV)) (h : S=U.val) (F : Stock (localNetwork B.G S T.label))
      (valid : Feasible _ (localCap B.G B.c S T.label) F) :
      ∃ J : Stock P.graph, Feasible _ P.caps J ∧ value J=value F := by
    subst S
    exact LoopRelabel.feasible_value (roots:=P.graph.terminal) (injective:=P.graph.terminal_injective)
      P.same_edges.symm P.caps F valid
  exact move old U.minVertex_spec.2 F ok

theorem center_saturates (P : PhysicalBlock B U fallback) (dual : PinnedDuality B.G)
    (center : P.specification.site=.center) :
    ∃ J : Stock P.graph, Feasible _ P.caps J ∧ SaturatedPairing P.graph P.caps J := by
  let T := P.specification
  obtain ⟨F,opt,tight,_⟩ := T.strict dual
  obtain ⟨J,feas,val⟩ := P.pull_stock F opt.1
  refine ⟨J,feas,(ceiling_iff_saturated feas).mp ?_⟩
  have top : T.island.constantRow .center (fun e => (T.caps e : ℝ)) = terminalCeiling T.graph T.caps :=
    center_ceiling B.G B.c _ T.label _ _
  have cap : terminalCeiling P.graph P.caps=terminalCeiling T.graph T.caps := by
    unfold terminalCeiling
    exact Finset.sum_congr rfl fun t _ => congrArg Nat.cast (P.terminal_degree t)
  rw [val,cap,←top]
  simpa only [show T.site=.center from center] using tight

/-- The same submitted rows and edge prices also certify the canonical
block. These two graphs have identical named vertices and edge IDs. -/
theorem accepted (P : PhysicalBlock B U fallback) (rep : Report P.graph) (ok : rep.check P.caps=true) :
    (⟨rep.rows,rep.denominator,rep.prices⟩ : Report P.specification.graph).check P.specification.caps=true := by
  let T := P.specification
  have eq := P.same_edges
  have check := LoopRelabel.check (roots:=(localNetwork B.G U.val P.label).terminal)
    (injective:=(localNetwork B.G U.val P.label).terminal_injective)
    eq P.caps 1 rep.rows rep.denominator rep.prices ok
  change OutputCheck.check (localNetwork B.G (zeroComponent B.G B.c U.minVertex) T.label)
    (localCap B.G B.c (zeroComponent B.G B.c U.minVertex) T.label) 1 rep.rows rep.denominator rep.prices = true
  rw [U.minVertex_spec.2]
  exact check

open PositiveSweepWork
open private labelsReport labels_cost from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork

private def blockAt (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (pins : Fin B.G.nE → Pinned B.G) (source : ∀ e, pins e=PortPrices.pin hn hm B.c e)
    (U : Component B.G B.c) (selection : FrozenSiteQuery.Result B.c U.minVertex) : PhysicalBlock B U fallback :=
  match selection with
  | .center h => ⟨n,m,.center h,fun e => PortPrices.directCenter (pins e) U.val fallback e,
      fun arm => by simp only [source,PortPrices.directCenter_eq];rw [←U.minVertex_spec.2];exact PortPrices.centerBank_eq B hn hm arm fallback h⟩
  | .midpoint a d h => ⟨2,2,.midpoint a d h,fun e => PortPrices.midpointBank (pins e) U.val a d e,
      fun arm => by simp only [source];rw [←U.minVertex_spec.2];exact PortPrices.midpointBank_eq B hn hm arm a d h⟩

/-- Materialized block family with an exact sum of the scalar-query charges
returned by the edge and site probes. -/
structure Catalog (B : Instance n m) (fallback : Terminal n m) where
  index : FrozenComponentIndex.Index B.G B.c
  entries : Vector ((U : Component B.G B.c) × PhysicalBlock B U fallback) index.ids.length
  keys : ∀ i : Fin index.ids.length, (entries[i.val]).1=index.equiv i
  edgeOps : Nat
  siteOps : Nat
  flags : Vector Bool B.G.nE
  index_eq : index=B.componentIndex
  flags_eq : flags=WalkTrace.mask B
  indexOps : Nat
  indexBound : indexOps≤32*(1+B.G.nV+B.G.nE)^2

def Catalog.get (C : Catalog B fallback) (U : Component B.G B.c) : PhysicalBlock B U fallback :=
  let i := C.index.equiv.symm U
  let item := C.entries[i.val]
  ((C.keys i).trans (C.index.equiv.apply_symm_apply U)) ▸ item.2

/-- Compute each physical edge pin once and each physical island once.
Both vectors are allocated before any local integral solver runs. -/
def prepareWith (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (classify : (U : Component B.G B.c) → (pins : Fin B.G.nE→Pinned B.G) →
      (∀ e,pins e=PortPrices.pin hn hm B.c e) →
      AlgorithmArithmeticSparse.Work (FrozenSiteQuery.Result B.c U.minVertex)) : Catalog B fallback :=
  let prices := Vector.ofFn (fun e : Fin B.G.nE => labelsReport (G:=B.G) hn hm (probe B.c e))
  let pins (e : Fin B.G.nE) := prices[e.val].value
  have source (e) : pins e=PortPrices.pin hn hm B.c e := by simp [pins,prices];rfl
  let shared := PinIndex.prepare B hn hm pins source
  let I := shared.index
  let blocks := Vector.ofFn (fun i : Fin I.ids.length =>
    let U := I.equiv i
    let selection := classify U pins source
    let P := blockAt B hn hm fallback pins source U selection.value
    ((⟨U,P⟩ : (W : Component B.G B.c) × PhysicalBlock B W fallback),selection.ops))
  ⟨I,blocks.map Prod.fst,fun i => by simp [blocks],∑ i : Fin B.G.nE, prices[i.val].ops,
    ∑ i : Fin I.ids.length, blocks[i.val].2,shared.mask,shared.index_eq,shared.mask_eq,shared.ops,shared.bound⟩

theorem prepareWith_siteOps (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (classify : (U : Component B.G B.c) → (pins : Fin B.G.nE→Pinned B.G) →
      (∀ e,pins e=PortPrices.pin hn hm B.c e) →
      AlgorithmArithmeticSparse.Work (FrozenSiteQuery.Result B.c U.minVertex))
    (limit : Component B.G B.c → ℕ)
    (bound : ∀ U pins source,(classify U pins source).ops ≤ limit U) :
    (prepareWith B hn hm fallback classify).siteOps ≤
      ∑ i : Fin B.componentIndex.ids.length,limit (B.componentIndex.equiv i) := by
  let C := prepareWith B hn hm fallback classify
  have own : C.siteOps≤∑ i : Fin C.index.ids.length,limit (C.index.equiv i) := by
    simp only [C,prepareWith,Vector.getElem_ofFn,Fin.eta]
    exact Finset.sum_le_sum (fun i _ => bound _ _ _)
  exact own.trans_eq (congrArg (fun I : FrozenComponentIndex.Index B.G B.c =>
    ∑ i : Fin I.ids.length,limit (I.equiv i)) C.index_eq)

def prepare (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m) : Catalog B fallback :=
  prepareWith B hn hm fallback fun U _ _ => FrozenSiteQuery.measured hn hm B.c U.minVertex
    (fun f h => B.core f h _ U.minVertex_spec.1)

set_option maxHeartbeats 900000 in
theorem prepare_work (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m) :
    let C := prepare B hn hm fallback
    C.edgeOps ≤ B.G.nE*allowance (1+B.G.nV+B.G.nE) ∧
    C.siteOps ≤ B.G.nV*(n*(allowance (2+B.G.nV+B.G.nE)+1)) := by
  let I := B.componentIndex
  have cap (e i : Fin B.G.nE) : probe B.c e i≤4*B.G.nE+1 := by
    have E := e.isLt
    have u := B.one i
    unfold probe
    split <;> omega
  have edges (e : Fin B.G.nE) := labels_cost hn hm (probe B.c e) (cap e)
  have count : I.ids.length≤B.G.nV := by simpa using I.distinct.length_le_card
  constructor
  · change (∑ i : Fin B.G.nE, (Vector.ofFn (fun e : Fin B.G.nE =>
      labelsReport (G:=B.G) hn hm (probe B.c e)))[i.val].ops) ≤ _
    simp only [Vector.getElem_ofFn,Fin.eta]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => edges i)
  · let site := fun (U : Component B.G B.c) =>
      FrozenSiteQuery.measured hn hm B.c U.minVertex (fun f h => B.core f h _ U.minVertex_spec.1)
    let limit := n*(allowance (2+B.G.nV+B.G.nE)+1)
    have bound := prepareWith_siteOps B hn hm fallback (fun U _ _ => site U)
      (fun _ => limit) (fun U _ _ => FrozenSiteQuery.measured_work hn hm B.c (fun e => (B.one e).le)
        U.minVertex (fun f h => B.core f h _ U.minVertex_spec.1))
    have h : (prepare B hn hm fallback).siteOps≤I.ids.length*limit := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using bound
    exact h.trans (Nat.mul_le_mul_right _ count)

structure Sewn (B : Instance n m) where
  paths : {ps : Counts B.G // Optimal B.G B.c (interpret 2 ps)}
  portProbes : ℕ
  parseOps : ℕ
  walkOps : ℕ
  fragmentOps : ℕ
  inputOps : ℕ
  inputBound : inputOps≤32*(1+B.G.nV+B.G.nE)^2
  fragmentBound : fragmentOps≤WalkTrace.fragmentLimit B.G
  walkBound : walkOps≤WalkTrace.walkLimit B.G
  parseBound : parseOps≤B.G.nV+(4*B.G.nE)*(18*(B.G.nV+1)^2)
  bounded : portProbes ≤ 16*B.G.nE^2 ∧ parseOps ≤ 73*(2+B.G.nV+B.G.nE)^3

private def collectRows (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (blocks : (U : Component B.G B.c) → PhysicalBlock B U fallback)
    (results : (U : Component B.G B.c) → {r : Report (blocks U).graph // r.check (blocks U).caps=true})
    (physical : Component B.G B.c → List RawPaths.Record)
    (same : physical=fun U => (results U).val.rows) (nd : NoSleeves.NoDirect B.c)
    (ids : FrozenComponentIndex.Index B.G B.c) (pack : Packed B.G)
    (dataEq : pack=⟨_,rowsInput B physical⟩) : Sewn B := by
  let reports (U) : Report (blocks U).specification.graph :=
    ⟨(results U).val.rows,(results U).val.denominator,(results U).val.prices⟩
  let accepted (U) := (blocks U).accepted (results U).val (results U).property
  let d := pinned_minmax B.G hn hm
  have valid : (rowsInput B physical).valid=true := by
    rw [same]
    exact reportInput_valid B d (fun U => (blocks U).specification) reports accepted
  let canon : Packed B.G := ⟨_,rowsInput B physical⟩
  let out := readPacked pack (by rw [dataEq];exact valid)
  have fee : inputFee B.G ids.ids.length pack.1≤32*(1+B.G.nV+B.G.nE)^2 := by
    apply inputFee_bound
    · simpa using ids.distinct.length_le_card
    · rw [dataEq]
      subst physical
      let packet := packetReport B d (fun U => (blocks U).specification) reports accepted
      simpa only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
        expanded_rows_capacity B packet.D (acceptedIndex B (fun U => (blocks U).specification) reports accepted)
          packet.atoms packet.sat nd
  refine ⟨⟨out.paths,?_⟩,out.portProbes,out.parseOps,out.walkOps,out.fragmentOps,
    inputFee B.G ids.ids.length pack.1,fee,?_,?_,?_,?_⟩
  all_goals
    dsimp only [out]
    rw [readPacked_eq pack canon dataEq valid]
    dsimp only [canon]
    subst physical
  · rw [WalkTrace.readMetered_paths]
    exact (readReports_correct B d (fun U => (blocks U).specification) reports accepted nd).1
  · exact readerFragmentFees B d (fun U => (blocks U).specification) reports accepted nd
  · exact readerWalkFees B d (fun U => (blocks U).specification) reports accepted nd
  · exact readerParseFees B d (fun U => (blocks U).specification) reports accepted nd
  · exact readerFees B d (fun U => (blocks U).specification) reports accepted nd

/-- Materialize each integral table once before joining its physical rows. -/
def collectPrepared (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (blocks : (U : Component B.G B.c) → PhysicalBlock B U fallback)
    (results : (U : Component B.G B.c) → {r : Report (blocks U).graph // r.check (blocks U).caps=true}) (nd : NoSleeves.NoDirect B.c) :
    {ps : Counts B.G // Optimal B.G B.c (interpret 2 ps)} := by
  let I := B.componentIndex
  let rows := Vector.ofFn (fun i : Fin I.ids.length => (results (I.equiv i)).val.rows)
  let physical (U : Component B.G B.c) := rows[(I.equiv.symm U).val]
  have same : physical = fun U => (results U).val.rows := by
    funext U
    simp only [physical,rows,Vector.getElem_ofFn,Fin.eta]
    exact congrArg (fun U => (results U).val.rows) (I.equiv.apply_symm_apply U)
  exact (collectRows B hn hm fallback blocks results physical same nd I
    ⟨_,rowsInput B physical⟩ rfl).paths

/-- Store report rows, solver operations and table initialization from each
component before sewing. Both totals read the same vector as the row reader. -/
def collectWithSetup (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (catalog : Catalog B fallback)
    (results : (U : Component B.G B.c) → AlgorithmArithmeticSparse.Work
      {r : Report (catalog.get U).graph // r.check (catalog.get U).caps=true} × ℕ)
    (nd : NoSleeves.NoDirect B.c) : AlgorithmArithmeticSparse.Work (Sewn B) × ℕ := by
  let I := catalog.index
  let runs := Vector.ofFn (fun i : Fin I.ids.length =>
    let run := results (I.equiv i)
    (run.1.value.val.rows,run.1.ops,run.2))
  let rows (U : Component B.G B.c) := runs[(I.equiv.symm U).val].1
  have same : rows=fun U => (results U).1.value.val.rows := by
    funext U
    simp only [rows,runs,Vector.getElem_ofFn,Fin.eta]
    exact congrArg (fun U => (results U).1.value.val.rows) (I.equiv.apply_symm_apply U)
  let pack := indexedInput B I catalog.flags rows
  have dataEq := indexedInput_eq B I catalog.flags rows catalog.index_eq catalog.flags_eq
  exact (⟨collectRows B hn hm fallback catalog.get (fun U => (results U).1.value) rows same nd I pack dataEq,
    ∑ i : Fin I.ids.length,runs[i.val].2.1⟩,∑ i : Fin I.ids.length,runs[i.val].2.2)

/-- Sum scalar operations when the supplied local solver already has indexed inputs. -/
def collectMetered (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (catalog : Catalog B fallback)
    (results : (U : Component B.G B.c) → AlgorithmArithmeticSparse.Work
      {r : Report (catalog.get U).graph // r.check (catalog.get U).caps=true}) (nd : NoSleeves.NoDirect B.c) :
    AlgorithmArithmeticSparse.Work (Sewn B) :=
  (collectWithSetup B hn hm fallback catalog (fun U => (results U,0)) nd).1

def collect (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (localSolve : (U : Component B.G B.c) → (P : PhysicalBlock B U fallback) →
      {r : Report P.graph // r.check P.caps=true}) (nd : NoSleeves.NoDirect B.c) :
    {ps : Counts B.G // Optimal B.G B.c (interpret 2 ps)} :=
  let catalog := prepare B hn hm fallback
  let blocks := catalog.get
  collectPrepared B hn hm fallback blocks (fun U => localSolve U (blocks U)) nd

end PhysicalBlock
end Multiflow.DoubleClique.Island.Frozen
