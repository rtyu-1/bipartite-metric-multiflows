import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCatalog
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedFrozenConnected

/-! Sew a connected, nonempty frozen cut after solving every local island
using rounded road-pairing prices. The catalog argument isolates the
queries that classify the islands from those that solve them. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenPhysical

open AlgorithmArithmeticSparse GeneratorAssembly Frozen LocalReports CompactEdges
open RoundedMidpointLeaf (SquareFee AnySquareFee)
open private pooled_price doubledCeiling from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports
open private red_opt liftRows from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports
open private pull from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity
open private swap_ceiling from Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
open private restore from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIndexedReports
open private collectRows from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBlocks

variable {n m : ℕ} {G : Network n m}

private def unitRed (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (a : Fin n) (half : Tight (redMass G c) a) (fee : SquareFee m := fun _ _ => 0) :
    Work (SmallPartCapacity.Output G c 1) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let Q := Pooling.network G tag
  let out := RoundedMidpointLeaf.square Q c unit (Pooling.innerEuler G tag c eu)
    (doubledCeiling G c) (pooled_price hm c sat a half) fee
  let ps := liftRows tag out.value.val
  exact ⟨⟨ps,red_opt a half sat out.value.val out.value.property,grid_interpret 1 (by decide) ps⟩,out.ops⟩

private def unitBlue (hn : 0<n) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (b : Fin m) (half : Tight (blueMass G c) b) (fee : SquareFee n := fun _ _ => 0) :
    Work (SmallPartCapacity.Output G c 1) := by
  let D := swapParts G
  have swapped : Saturates D.network c := by
    obtain ⟨F,valid,paired⟩ := sat
    have vf := (D.feasible c F).mpr valid
    refine ⟨D.stock F,vf,(ceiling_iff_saturated vf).mp ?_⟩
    rw [D.values,swap_ceiling,(ceiling_iff_saturated valid).mpr paired]
  let out := unitRed (G:=D.network) hn c unit (D.innerEuler c eu) swapped b half fee
  exact ⟨pull D c (by decide) out.value,out.ops⟩

/-- The charge counts the scalar pairing calls actually evaluated. -/
private def unitCenterMeasured (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (owner : HasOwner G c)
    (fee : AnySquareFee := fun {_} _ _ => 0) : Work (Checked G c) :=
  let out := match chooseOwner c owner with
    | .inl a => unitRed hm c unit eu sat a.val a.property fee
    | .inr b => unitBlue hn c unit eu sat b.val b.property fee
  ⟨saturatedReport c out.value.val out.value.property.1 sat,out.ops⟩

private def compactCenter (hn : 0<n) (hm : 0<m) (c : Fin G.nE → Nat) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (owns : HasOwner G c) (fee : AnySquareFee := fun {_} _ _ => 0) : Work (Checked G c) := by
  let Q := graph G c
  let table := ActiveTerminals.prepare Q 1 1
  let T : ActiveTerminals.View Q := table.value
  let one := fun _ : Fin Q.nE => 1
  have bound := ActiveTerminals.part_bounds Q 1 1
  have red : 0<T.red := (Nat.min_eq_left hn).symm.le.trans bound.1
  have blue : 0<T.blue := (Nat.min_eq_left hm).symm.le.trans bound.2
  let sub : Work (Checked T.graph one) := unitCenterMeasured (G:=T.graph) red blue one (fun _ => le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns)) (@fee)
  let restored := UnitEdgeReport.measured G c unit (T.checked one sub.value)
  exact ⟨restored.value,table.ops+sub.ops+(8*sub.value.val.rows.length+2)+restored.ops⟩


section Indexed
variable {p q : ℕ} {G : Network p q}
private def centerOn (hn : 0<p) (hm : 0<q) (H : Network p q) (d : Fin H.nE→Nat)
    (h : H=G) {c : Fin G.nE→Nat} (cap : HEq d c)
    (unit : ∀e,c e≤1) (eu : InnerEuler G c) (sat : Saturates G c) (owns : HasOwner G c)
    (fee : AnySquareFee := fun {_} _ _ => 0) :
    Work (Checked G c) := by
  have map (F : (K : Network p q)→(Fin K.nE→Nat)→Prop) (x : F G c) : F H d := by
    cases h; cases cap; exact x
  let r := compactCenter (G:=H) hn hm d (map (fun _ c => ∀e,c e≤1) unit)
    (map InnerEuler eu) (map Saturates sat) (map HasOwner owns) (@fee)
  exact ⟨restore h cap r.value,r.ops⟩

private def midpointOn {G : Network 2 2} (H : Network 2 2) (d : Fin H.nE→Nat)
    (h : H=G) {c : Fin G.nE→Nat} (cap : HEq d c) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (fee : SquareFee 2 := fun _ _ => 0) :
    Work (Checked G c) := by
  have u : ∀e,d e≤1 := by cases h;cases cap;exact unit
  have v : InnerEuler H d := by cases h;cases cap;exact eu
  let r := RoundedMidpointLeaf.compactMidpoint H d u v fee
  exact ⟨restore h cap r.value,r.ops⟩

end Indexed

open CutParity PhysicalBlock
variable {B : Frozen.Instance n m} {U : Component B.G B.c} {fallback : Terminal n m}
private def indexedReport (hn : 0<n) (hm : 0<m) (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → LocalReports.HasOwner P.graph P.caps)
    (fee : AnySquareFee := fun {_} _ _ => 0) :
    AlgorithmArithmeticSparse.Work (LocalReports.Checked P.graph P.caps) × ℕ := by
  rcases P with ⟨p,q,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    exact (centerOn hn hm I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler
      (P.center_saturates (pinned_minmax B.G hn hm) rfl) (owned h) (@fee),I.setupOps)
  | midpoint a d h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a d h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    exact (midpointOn I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler fee,I.setupOps)


/-- The original island sewing takes the actual checked rounded leaves.
Each component's table is materialized and measured before sewing. -/
def sew (B : Frozen.Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 3≤n) (hm : 3≤m) (nd : NoSleeves.NoDirect B.c)
    (catalog : Catalog B (.inl ⟨0, by omega⟩)) (fee : AnySquareFee := fun {_} _ _ => 0) : Work (UnitCleanup.Rows B.G B.c 2) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let fallback : Terminal n m := .inl ⟨0,pn⟩
  let blocks := catalog.get
  let T := fun U => (blocks U).specification
  have owned (U) (center : ∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) :
      LocalReports.HasOwner (blocks U).graph (blocks U).caps := by
    have canonical := center_owner B normal connected nonempty (by omega) (by omega) nd T U center
    simp only [LocalReports.HasOwner,LocalReports.Tight,LocalReports.redMass,LocalReports.blueMass,
      terminal_degree]
    exact canonical
  let results (U) := indexedReport pn pm (blocks U) (owned U) (@fee)
  let run := collectWithSetup B pn pm fallback catalog results nd

  let v := run.1.value
  have unit : ∀ z∈v.paths.val,z.2=1 := by
    have packed (p : Packed B.G) (ok : p.2.valid=true) : ∀ z∈(readPacked p ok).paths,z.2=1 := by
      rw [readPacked,WalkTrace.readMetered_paths]
      intro z mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
    dsimp only [v,run,collectWithSetup,collectRows]
    exact packed _ _
  exact ⟨⟨v.paths.val,v.paths.property,fun z mem => by have := unit z mem; omega⟩,
    catalog.edgeOps+catalog.siteOps+run.1.ops+v.portProbes+v.parseOps+v.walkOps+v.fragmentOps+
      run.2+catalog.indexOps+v.inputOps⟩

/-- The same rounded edge and anchored site labels determine this catalog.
Its stored costs and all local road solves contribute to the counter. -/
def read {c : Fin G.nE→ℕ} (hn : 3≤n) (hm : 3≤m) (base : ℕ) (data : LiveCore.FrozenInput G c base)
    (nd : NoSleeves.NoDirect c)
    (reach : ∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (live : data.cut≠[]) (catalogFee : RoundedSiteQuery.Fee n m := fun _ _ => 0)
    (squareFee : AnySquareFee := fun {_} _ _ => 0) : Work (UnitCleanup.Rows G c 2) :=
  let B : Frozen.Instance n m := ⟨G,c,data.one,data.core,data.cut,data.correct⟩
  let catalog := RoundedFrozenCatalog.prepare B (by omega) (by omega) reach live (.inl ⟨0,by omega⟩) catalogFee
  sew B data.normal reach live hn hm nd catalog (@squareFee)

end Multiflow.DoubleClique.Island.RoundedFrozenPhysical
