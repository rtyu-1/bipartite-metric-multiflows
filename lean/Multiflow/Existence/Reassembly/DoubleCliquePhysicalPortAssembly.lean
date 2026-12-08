import Multiflow.Center.NeighborLabels.DoubleCliqueGoodStarAtlas
import Multiflow.Center.Matchings.DoubleCliquePhysicalPortCount

/-! Assemble the local witnesses on ordinary vertices into a canonical
layout of the original graph. All three kinds of edges retain their
physical identifiers. -/
namespace Karzanov.DoubleClique.GoodStarAtlas
noncomputable section
open Island CutParity Island.ExteriorPrice Island.ExteriorPrice.SingleArm CanonicalCuts
open scoped Classical
variable {n m : ℕ} {B : UniqueCenterFailure n m}

abbrev AAASites (A : GoodStarAtlas B) := {u : OrdinaryVertex B // (A u).activePorts.card=3}
abbrev ABBSites (A : GoodStarAtlas B) := {u : OrdinaryVertex B // (A u).activePorts.card≠3}

private def nativePort (A : GoodStarAtlas B) (u : OrdinaryVertex B) : Fin 3 ↪ Fin B.G.nE where
  toFun i := (A u).D.arm (port i)
  inj' := (A u).D.arm.injective.comp (by decide +kernel : Function.Injective port)

private theorem color_two (x y : Terminal n m) (d : dist x y=2) : terminalBlue x=terminalBlue y := by
  cases x <;> cases y <;> simp_all [dist,terminalBlue]

private theorem ne_two (x y : Terminal n m) (d : dist x y=2) : x≠y := by
  rintro rfl; cases x <;> simp [dist] at d

private theorem color_one (x y : Terminal n m) (d : dist x y=1) : terminalBlue x≠terminalBlue y := by
  cases x <;> cases y <;> simp_all [dist,terminalBlue] <;> split at d <;> contradiction

set_option maxHeartbeats 400000 in
/-- Splitting the actual ordinary vertices by active degree turns their
locally classified half-edges into the active and inactive incidences
of a canonical port layout. -/
def localPorts (A : GoodStarAtlas B) (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H) : LocalPorts B.G A.AAASites A.ABBSites := by
  classical
  let split : A.AAASites ⊕ A.ABBSites ≃ OrdinaryVertex B := Equiv.sumCompl (fun u => (A u).activePorts.card=3)
  let site := split.toEmbedding.trans (Function.Embedding.subtype _)
  let arm := split.toEmbedding.trans A.arm
  have range (e : Fin B.G.nE) : e∈Set.range arm ↔ e∈Set.range A.arm := by
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨split x,rfl⟩
    · rintro ⟨v,rfl⟩; exact ⟨split.symm v,congrArg A.arm (split.apply_symm_apply v)⟩
  let edges (b : Bool) := {e : Fin B.G.nE // e∉Set.range arm ∧ A.active e=b}
  have nonarm {b : Bool} (e : edges b) : e.val ∉ Set.range A.arm := fun h => e.property.1 ((range _).mpr h)
  let endpoint (b : Bool) (e : edges b) (side : Bool) := A.endpoint e.val (nonarm e) side
  let label (b : Bool) (u : OrdinaryVertex B) := Finset.univ.filter (fun i : Fin 3 => A.active (nativePort A u i)=b)
  have degree (b : Bool) (u : OrdinaryVertex B) :
      (∑ e : edges b, ((if endpoint b e false=u then 1 else 0)+(if endpoint b e true=u then 1 else 0))) = (label b u).card := by
    apply physical_port_count (Function.Embedding.subtype _) (fun e => endpoint b e false) (fun e => endpoint b e true) u
      (fun e => A.apart _ _) (label b u) (nativePort A u)
    · intro e inc
      obtain ⟨i,eq⟩ := (A.cover_port e.val _ u).mp (inc.imp Eq.symm Eq.symm)
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
      change A.active ((A u).D.arm (port i))=b
      rw [eq]; exact e.property.2
    · intro i hi
      have off := A.port_nonarm u i
      let e : edges b := ⟨nativePort A u i,fun ha => off ((range _).mp ha),(Finset.mem_filter.mp hi).2⟩
      exact ⟨e,rfl,((A.cover_port e.val _ u).mpr ⟨i,rfl⟩).imp Eq.symm Eq.symm⟩
  have activeLabel (u : OrdinaryVertex B) : label true u=(A u).activePorts := by
    ext i
    simpa only [label,Finset.mem_filter,Finset.mem_univ,true_and] using A.port_active hn hm dual u i
  have inactiveLabel (u : OrdinaryVertex B) : label false u=Finset.univ\(A u).activePorts := by
    ext i
    simp only [label,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    rw [←A.port_active hn hm dual]
    change (A.active ((A u).D.arm (port i))=false) ↔ _
    cases A.active ((A u).D.arm (port i)) <;> decide
  let root (u : OrdinaryVertex B) := (A u).s
  let activeEnd (e : edges true) (side : Bool) := split.symm (endpoint true e side)
  let inactiveEnd (e : edges false) (side : Bool) : A.ABBSites := ⟨endpoint false e side,by
    have eq := A.inactive_site hn hm dual e.val (nonarm e) e.property.2 side
    change (A (endpoint false e side)).activePorts.card≠3
    change (A (endpoint false e side)).activePorts.card=1 at eq
    omega⟩
  have inactiveJoin (e : edges false) : B.G.Joins e.val (inactiveEnd e false).val.val (inactiveEnd e true).val.val := A.join e.val (nonarm e)
  have chain (e : edges false) (u v : A.ABBSites) (h : Ends (fun e => inactiveEnd e false) (fun e => inactiveEnd e true) e u v) :
      B.G.Joins e.val v.val.val u.val.val := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (inactiveJoin e).symm
    · exact inactiveJoin e
  refine {
    site := site
    ordinary := fun x => (split x).property
    root := fun x => root (split x)
    arm := arm
    armEdge := fun x => A.arm_join (split x)
    active := A.active
    left := fun e => activeEnd e false
    right := fun e => activeEnd e true
    activeEdge := ?_
    activeDegree := ?_
    same := ?_
    different := ?_
    first := fun e => inactiveEnd e false
    last := fun e => inactiveEnd e true
    inactiveEdge := inactiveJoin
    inactiveDegree := ?_
    opposite := ?_
    neighbors := ?_ }
  · intro e
    change B.G.Joins e.val (split (split.symm _)).val (split (split.symm _)).val
    simp only [Equiv.apply_symm_apply]; exact A.join e.val (nonarm e)
  · intro v
    have eq (e : edges true) (b : Bool) : activeEnd e b=v ↔ endpoint true e b=split v := split.symm_apply_eq
    simp_rw [eq]
    rw [degree,activeLabel]
    rcases v with x|x
    · exact x.property
    · exact (A x.val).degree.resolve_left x.property
  · intro e
    change terminalBlue (root (split (split.symm (endpoint true e false)))) = terminalBlue (root (split (split.symm (endpoint true e true))))
    simp only [Equiv.apply_symm_apply]
    have span := (A.classes e.val (nonarm e)).mp e.property.2
    exact color_two _ _ span
  · intro e
    change root (split (split.symm (endpoint true e false))) ≠ root (split (split.symm (endpoint true e true)))
    simp only [Equiv.apply_symm_apply]
    have span := (A.classes e.val (nonarm e)).mp e.property.2
    exact ne_two _ _ span
  · intro v
    have eq (e : edges false) (b : Bool) : inactiveEnd e b=v ↔ endpoint false e b=v.val := Subtype.ext_iff
    simp_rw [eq]
    rw [degree,inactiveLabel,Finset.card_sdiff (Finset.subset_univ _)]
    have h := (A v.val).degree.resolve_left v.property
    simp only [Finset.card_univ,Fintype.card_fin,h]
  · intro e
    have span := A.inactive_roots hn hm dual e.val (nonarm e) e.property.2
    exact color_one _ _ span
  · intro e f diff x v y p q
    exact A.two_neighbors hn hm dual (fun id => diff (Subtype.ext id)) e.property.2 f.property.2 (chain e x v p) (chain f v y q).symm

/-- Every ordinary-site atlas with AAA/ABB witnesses supplies a layout
on the native physical unit graph. -/
theorem hasCanonicalLayout (A : GoodStarAtlas B) (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H) : HasCanonicalLayout B.G :=
  (A.localPorts hn hm dual).hasCanonicalLayout

end
end Karzanov.DoubleClique.GoodStarAtlas
