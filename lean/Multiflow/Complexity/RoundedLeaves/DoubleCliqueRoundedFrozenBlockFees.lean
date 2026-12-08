import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCenterFees
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareEntryFees
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCollectFees

/-! The physical index constructs the same local reports when scalar queries
carry fees. The midpoint's fee includes its first scalar lookup. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenPhysical
open AlgorithmArithmeticSparse GeneratorAssembly Frozen LocalReports CutParity
open Frozen.PhysicalBlock hiding indexedReport
open RoundedMidpointLeaf (SquareFee AnySquareFee)
open private centerOn midpointOn indexedReport from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenPhysical
variable {n m : ℕ} {B : Frozen.Instance n m} {U : Component B.G B.c} {fallback : Terminal n m}

def blockFee (hn : 0<n) (hm : 0<m) (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → HasOwner P.graph P.caps)
    (fee : AnySquareFee) : ℕ := by
  rcases P with ⟨a,b,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    exact compactFee hn hm P.caps P.innerEuler (owned h) (@fee)
  | midpoint a b h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a b h,l,active⟩
    let Q := CompactEdges.graph P.graph P.caps
    exact ((RoundedMidpointLeaf.Visits.freshReads Q (fun _ => 1)
      (UnitCopyRead.innerEuler P.graph P.caps P.innerEuler)).map (fun q => fee q.1 q.2)).sum

private theorem midpointOn_fee {G : Network 2 2} (H : Network 2 2) (d : Fin H.nE→Nat)
    (h : H=G) {c : Fin G.nE→Nat} (hc : HEq d c) (u : ∀e,c e≤1) (eu : InnerEuler G c)
    (fee : SquareFee 2) :
    let Q := CompactEdges.graph G c
    (midpointOn H d h hc u eu fee).value=(midpointOn H d h hc u eu).value ∧
    (midpointOn H d h hc u eu fee).ops=(midpointOn H d h hc u eu).ops+
      ((RoundedMidpointLeaf.Visits.freshReads Q (fun _ => 1) (UnitCopyRead.innerEuler G c eu)).map
        (fun q => fee q.1 q.2)).sum := by
  cases h
  cases hc
  exact RoundedMidpointLeaf.Visits.compact_fee _ _ u eu fee

theorem indexed_fee (hn : 0<n) (hm : 0<m) (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → HasOwner P.graph P.caps)
    (fee : AnySquareFee) :
    let a := indexedReport hn hm P owned
    let b := indexedReport hn hm P owned (@fee)
    b.1.value=a.1.value ∧ b.1.ops=a.1.ops+blockFee hn hm P owned (@fee) ∧ b.2=a.2 := by
  rcases P with ⟨a,b,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    obtain ⟨value,work⟩ := centerOn_fee hn hm I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler
      (P.center_saturates (pinned_minmax B.G hn hm) rfl) (owned h) (@fee)
    exact ⟨value,work,rfl⟩
  | midpoint a b h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a b h,l,active⟩
    let I := LocalNetworkIndex.prepare B.G B.c U.val l
    obtain ⟨value,work⟩ := midpointOn_fee I.graph I.cap I.graph_eq I.cap_eq P.unit P.innerEuler fee
    exact ⟨value,work,rfl⟩

/-- Updating only the catalog charges and pricing the local square calls
leaves every sewn output row unchanged. -/
theorem sew_fee (B : Frozen.Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 3≤n) (hm : 3≤m) (nd : NoSleeves.NoDirect B.c)
    (catalog : Catalog B (.inl ⟨0, by omega⟩)) (edge site : ℕ) (fee : AnySquareFee)
    (owned : ∀ (U : Component B.G B.c),
      (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → HasOwner (catalog.get U).graph (catalog.get U).caps) :
    let marked := {catalog with edgeOps:=edge,siteOps:=site}
    let a := sew B normal connected nonempty hn hm nd catalog
    let b := sew B normal connected nonempty hn hm nd marked (@fee)
    b.value=a.value ∧ b.ops+(catalog.edgeOps+catalog.siteOps)=a.ops+(edge+site)+
      ∑ i,blockFee (by omega) (by omega) (catalog.get (catalog.index.equiv i)) (owned _) (@fee) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let fallback : Terminal n m := .inl ⟨0,pn⟩
  let old U := indexedReport pn pm (catalog.get U) (owned U)
  let marked U := indexedReport pn pm (catalog.get U) (owned U) (@fee)
  let extra U := blockFee pn pm (catalog.get U) (owned U) (@fee)
  let a := collectWithSetup B pn pm fallback catalog old nd
  let b := collectWithSetup B pn pm fallback catalog marked nd
  obtain ⟨value,ops,setup⟩ := collectWithSetup_fee B pn pm fallback catalog old marked nd extra
    (fun U => indexed_fee pn pm (catalog.get U) (owned U) (@fee))
  change b.1.value=a.1.value at value
  change b.1.ops=a.1.ops+∑ i,extra (catalog.index.equiv i) at ops
  change b.2=a.2 at setup
  have rows_ext {G : Network n m} {c : Fin G.nE→ℕ} {a b : UnitCleanup.Rows G c 2}
      (h : a.paths=b.paths) : a=b := by cases a; cases b; simp_all
  refine ⟨rows_ext ?_,?_⟩
  · change b.1.value.paths.val=a.1.value.paths.val
    rw [value]
  · change edge+site+b.1.ops+b.1.value.portProbes+b.1.value.parseOps+b.1.value.walkOps+
        b.1.value.fragmentOps+b.2+catalog.indexOps+b.1.value.inputOps+(catalog.edgeOps+catalog.siteOps)=
      catalog.edgeOps+catalog.siteOps+a.1.ops+a.1.value.portProbes+a.1.value.parseOps+a.1.value.walkOps+
        a.1.value.fragmentOps+a.2+catalog.indexOps+a.1.value.inputOps+(edge+site)+
          ∑ i,extra (catalog.index.equiv i)
    rw [value,ops,setup]
    ac_rfl

end Multiflow.DoubleClique.Island.RoundedFrozenPhysical
