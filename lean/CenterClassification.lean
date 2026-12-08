import Multiflow.Center.NeighborLabels.DoubleCliqueAABActiveReceiver
import Multiflow.Center.Matchings.DoubleCliqueCenterProgressMatchingExit
import Multiflow.Center.Configuration.DoubleCliquePositiveResidual

/-! A physical good-star atlas on the positive residual suffices to contradict
the failed split scan. An all-active region cannot be monochromatic. The
remaining ports themselves give an integral matching, with no matching
algorithm and no traversal of the inactive cycles. -/
namespace Karzanov.DoubleClique
open Island Island.CenterProgress Island.ExteriorPrice Island.ExteriorPrice.SingleArm
open private port_at terminal_arm from Multiflow.Center.NeighborLabels.DoubleCliqueGoodStarAtlas
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} {B : PositiveCenterResidual n m}
namespace GoodStarAtlas
variable (A : GoodStarAtlas B)

private theorem trueArm {u : OrdinaryVertex B} {e t} (j : B.G.Joins e u.val (B.G.terminal t)) :
    A.arm u=e ∧ t=(A u).s := by
  obtain ⟨w,hw⟩ := terminal_arm A j
  have same := TerminalArmEdge.unique_site w.property u.property (hw ▸ A.arm_join w) j
  have eq : w=u := Subtype.ext same.1
  subst w
  exact ⟨hw,same.2.symm⟩

private theorem full_ports (u : OrdinaryVertex B) (full : (A u).activePorts.card=3) :
    ∀ i : Fin 3, dist (A u).s ((A u).W.root i)=2 := by
  have allPorts : (A u).activePorts = Finset.univ := Finset.eq_univ_of_card _ (by simpa using full)
  exact fun i => (Finset.mem_filter.mp (show i∈(A u).activePorts by rw [allPorts]; exact Finset.mem_univ _)).2

private theorem full_neighbor (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    {u v : OrdinaryVertex B} {e} (j : B.G.Joins e u.val v.val) (full : (A u).activePorts.card=3) :
    (A v).activePorts.card=3 ∧ terminalBlue (A u).s = terminalBlue (A v).s := by
  classical
  obtain ⟨i,_,near⟩ := port_at A j
  obtain ⟨p,_,back⟩ := port_at A j.symm
  have act := A.full_ports u full i
  obtain ⟨far,_,atP⟩ := (A u).W.active_reciprocity (A v).W hn hm dual i p act near back
  have clr {s t : Terminal n m} (far : dist s t=2) : terminalBlue s = terminalBlue t := by
    cases s <;> cases t <;> simp_all [dist,terminalBlue]
  refine ⟨?_,clr far⟩
  by_contra no
  have miss : ∃ k : Fin 3, k ∉ (A v).activePorts := by
    by_contra! all
    have univ := Finset.eq_univ_of_forall all
    exact no (by rw [univ]; decide)
  obtain ⟨k,hk⟩ := miss
  have onBack : dist (A v).s ((A v).W.root p)=2 := by
    rw [atP]; have sym : dist (A v).s (A u).s=dist (A u).s (A v).s := by exact_mod_cast NeighborBounds.sym _ _
    exact sym.trans far
  have off : dist (A v).s ((A v).W.root k)=1 := ((A v).W.root_distance_cases k).resolve_right
    (fun on => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩))
  have pk : p≠k := by intro h; rw [h] at onBack; omega
  obtain ⟨q,hq⟩ := (by decide +kernel : ∀ i : Fin 3, ∃ q : Fin 3, q≠i) i
  have wrong := (A v).W.only_active_at_receiver (A u).W hn hm dual p k i pk onBack off back near q hq
  have expected := A.full_ports u full q
  omega

private theorem single_port (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (u : OrdinaryVertex B) : (A u).activePorts.card=1 := by
  classical
  let color (v : Fin B.G.nV) := if h : CutParity.Ordinary B.G v then terminalBlue (A ⟨v,h⟩).s else false
  let allActive (v : Fin B.G.nV) := ∃ h : CutParity.Ordinary B.G v, (A ⟨v,h⟩).activePorts.card=3
  apply (A u).degree.resolve_left
  intro three
  apply no_all_active B.c B.uniquePin ⟨0, by omega⟩ ⟨0,by omega⟩ allActive color
    (fun _ h => h.choose) _ _ u.val ⟨u.property,three⟩
  · rintro e v w j ⟨ov,hv⟩ ow
    obtain ⟨full,eq⟩ := A.full_neighbor hn hm dual (u := ⟨v,ov⟩) (v := ⟨w,ow⟩) j hv
    exact ⟨⟨ow,full⟩,by simpa only [color,dif_pos ov,dif_pos ow] using eq⟩
  · rintro e v t j ⟨ov,_⟩
    simp only [color,dif_pos ov]
    exact congrArg terminalBlue (A.trueArm (u := ⟨v,ov⟩) j).2

/-- The selected ordinary edges are precisely the physical active edges;
there is exactly one at each ordinary vertex, including the receiver. -/
noncomputable def rootedMatching (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H) :
    RootedMatching B.G := by
  classical
  let active := Finset.univ.filter (fun e => A.active e=true)
  have nonarm {e : Fin B.G.nE} (he : e∈active) : e∉Set.range A.arm := by
    intro h
    have on := (Finset.mem_filter.mp he).2
    simp [GoodStarAtlas.active,h] at on
  refine {
    root := fun u => (A u).s
    arm := A.arm
    joins := A.arm_join
    onlyArm := fun v e t j => (A.trueArm (u:=v) j).1
    selected := active
    ordinary := fun e h => ⟨(A.endpoint e (nonarm h) false).property,(A.endpoint e (nonarm h) true).property⟩
    reward := fun e h => (A.classes e (nonarm h)).1 (Finset.mem_filter.mp h).2
    matching := ?_ }
  intro v
  obtain ⟨i,only⟩ := Finset.card_eq_one.mp (A.single_port hn hm dual v)
  let e := (A v).D.arm (port i)
  have own : i∈(A v).activePorts := by rw [only]; simp
  have on : e∈active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(A.port_active hn hm dual v i).2 own⟩
  refine ⟨e,⟨on,incident ((A v).D.joined (port i))⟩,?_⟩
  rintro f ⟨hf,hit⟩
  have absent := nonarm hf
  have raw : v=A.endpoint f absent false ∨ v=A.endpoint f absent true :=
    hit.imp (fun p => Subtype.ext p.symm) (fun p => Subtype.ext p.symm)
  obtain ⟨k,hk⟩ := (A.cover_port f absent v).1 raw
  have onK := (A.port_active hn hm dual v k).1 (by rw [hk]; exact (Finset.mem_filter.mp hf).2)
  have eq := Finset.mem_singleton.mp (only ▸ onK)
  exact hk.symm.trans (congrArg (fun j => (A v).D.arm (port j)) eq)
end GoodStarAtlas

/-- The actual positive residual cannot have an ordinary vertex after both
scans have missed. Any such vertex yields a specific lossless split. -/
theorem Island.PositiveCenterResidual.no_rejected_forks (B : PositiveCenterResidual n m)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (v : Fin B.G.nV) (ov : CutParity.Ordinary B.G v) : False := by
  obtain ⟨A⟩ := B.goodStarAtlas_of_noAAB hn hm dual (B.noAAB hn hm dual)
  let C : CenterProgress.Input n m := ⟨B.G,B.c,B.normal,B.one,B.noDirect,B.uniquePin,
    fun {w} D S opt => B.rejected w D S opt.1⟩
  exact RootedMatching.contradicts_miss (B:=C) (A.rootedMatching hn hm dual) ⟨v,ov⟩ (B.noLoop v ov) dual

end Karzanov.DoubleClique
