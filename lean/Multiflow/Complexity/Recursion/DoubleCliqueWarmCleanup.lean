import Multiflow.Algorithm.Certificates.DoubleCliqueSmoothForkCache
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenArchiveLoss
import Multiflow.Complexity.Recursion.DoubleCliqueMixedCleanupScore
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitCleanup
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchGrid

/-! Perform one stable-ID cleanup at a stopped mixed phase. The inherited
archive keeps its cardinality. Loop stripping introduces no pending
vertices, and a suppressed pair introduces exactly its two tips. -/
namespace Multiflow.DoubleClique.Island.WarmCleanup
open OptimizedPricing GeneratorAssembly EdgePriceQuery FrozenEdgeArchive UnitCleanup PairRowsRead PersistentForkLoop
open private strip_eq from Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
open private scan_work read_work from Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitCleanup
variable {n m k S : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

structure Step (hn : 0<n) (hm : 0<m) (k S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (a : Archive G c) where
  graph : Network n m
  capacity : Fin graph.nE→ℕ
  archive : Archive graph capacity
  ids : archive.ids=a.ids
  retained : a.live.card≤archive.live.card+2
  smaller : BridgeMassOrder.score graph capacity+1≤BridgeMassOrder.score G c
  queue : List (Fin graph.nV)
  length : queue.length≤2
  unit : ∀ e,capacity e≤1
  even : InnerEuler graph capacity
  four : FrozenBatchGrid.FourBound graph capacity
  mass : ForkTagPotential.mass graph capacity≤ForkTagPotential.mass G c
  drop : ForkTagPotential.size graph capacity<ForkTagPotential.size G c
  cache : Cached (PureTagResume.prices hn hm) graph capacity queue
  same : PureTagResume.prices hn hm graph capacity=PureTagResume.prices hn hm G c
  restore : Rows graph capacity k → Restore G c k (128*(k+1)*S^2)

inductive Outcome (hn : 0<n) (hm : 0<m) (k S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (a : Archive G c) where
  | ready (shape : ∀ x,CutParity.Ordinary G x → degree G c x=0 ∨ degree G c x=4)
      (loops : ∀ i,0<c i → (G.edge i).1≠(G.edge i).2)
  | next (result : Step hn hm k S G c a)

structure Inspection (hn : 0<n) (hm : 0<m) (k S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (a : Archive G c) where
  result : Outcome hn hm k S G c a
  ops : ℕ
  paid : ops≤96*S^2

private def findLoop (G : Network n m) (c : Fin G.nE→ℕ) :=
  (List.finRange G.nE).find? (fun e => decide (0<c e ∧ (G.edge e).1=(G.edge e).2))

private theorem strip_drop (e : Fin G.nE) (p : 0<c e) (flat : (G.edge e).1=(G.edge e).2) :
    ForkTagPotential.size G (TwoArmSmooth.strip G c)<ForkTagPotential.size G c := by
  have fall := Finset.sum_lt_sum (fun j (_ : j∈Finset.univ) => TwoArmSmooth.strip_le (G:=G) (c:=c) j)
    ⟨e,Finset.mem_univ _,by rwa [strip_eq,if_pos flat]⟩
  have mass := CleanupMass.strip_mass (G:=G) (c:=c)
  unfold ForkTagPotential.size ForkPhaseSchedule.size
  omega

private theorem pair_drop {v} (P : ForkRows 1 G c v) :
    ForkTagPotential.size (graph P) (cap P)<ForkTagPotential.size G c := by
  have fall := TwoArmSmooth.volume P
  have mass := CleanupMass.pair_le P
  unfold ForkTagPotential.size ForkPhaseSchedule.size
  change 1+G.nV+(G.nE+1)+2*(∑ j,cap P j)+8*ForkTagPotential.mass _ _<_ 
  omega

/-- The loop scan visits at most the old slot count. The subsequent degree
scan ends at its first live pair. The physical inverse records and reads
one pair of original edge IDs when a new chord is traversed. -/
def inspect (hn : 0<n) (hm : 0<m) (hk : 0<k) (S : ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (a : Archive G c) (unit : ∀ i,c i≤1)
    (eu : InnerEuler G c) (four : FrozenBatchGrid.FourBound G c)
    (cache : Cached (PureTagResume.prices hn hm) G c []) (room : ForkTagPotential.size G c≤S) :
    Inspection hn hm k S G c a := by
  let W := PureTagResume.prices hn hm 
  let law := fun H : Network n m => BoundedQuery.exact_value (G:=H) hn hm
  have vs : 1+G.nV+G.nE≤S := by
    unfold ForkTagPotential.size ForkPhaseSchedule.size at room; omega
  have terminals : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have basic : 1+n+m+G.nV+G.nE≤2*S := by omega
  have es : G.nE≤S^2 := (show G.nE≤S by omega).trans (by simpa [sq] using Nat.le_mul_of_pos_right S (show 0<S by omega))
  match h : findLoop G c with
  | some e =>
    have ok : 0<c e ∧ (G.edge e).1=(G.edge e).2 := of_decide_eq_true (List.find?_some (p:=fun j => decide (0<c j ∧ (G.edge j).1=(G.edge j).2)) h)
    have retained : a.live.card≤(a.strip hn hm).live.card+2 := by
      have loss := a.strip_dead hn hm unit
      have before := a.dead_live
      have after := (a.strip hn hm).dead_live
      change (a.strip hn hm).dead.card+(a.strip hn hm).live.card=a.ids.card at after
      omega
    refine ⟨.next ⟨G,TwoArmSmooth.strip G c,a.strip hn hm,rfl,retained,MixedTreeCredit.strip_score e ok.1 ok.2,[],by simp,
      fun j => (TwoArmSmooth.strip_le j).trans (unit j),TwoArmSmooth.strip_even eu,
      fun x ord => (TwoArmSmooth.strip_degree_le x).trans (four x ord),CleanupMass.strip_mass,strip_drop e ok.1 ok.2,
      SmoothForkCache.strip W law four [] cache,TwoArmSmooth.strip_scalar W law,?_⟩,6*G.nE,by omega⟩
    exact fun s => ⟨⟨s.paths,TwoArmSmooth.strip_optimal hn hm s.optimal,s.positive⟩,0,Nat.zero_le _⟩
  | none =>
    have off (i) (p : 0<c i) : (G.edge i).1≠(G.edge i).2 := by
      intro flat
      have no := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp [p,flat] at no
    have free : PhysicalForks.Loopless G c := fun x i pos flat => off i pos (by rw [flat])
    let t : Terminal n m := .inl ⟨0,hn⟩
    let scan := TwoArmSmooth.inspectWithWork t unit free
    have paid : 5*G.nE+scan.2≤96*S^2 := by
      have bound := (Nat.add_le_add_left (TwoArmSmooth.inspect_ops t unit free) G.nE).trans (scan_work basic)
      change G.nE+scan.2≤17*(2*S)^2 at bound
      nlinarith only [bound,es,Nat.zero_le (S^2)]
    match event : scan.1 with
    | none =>
      have miss := (TwoArmSmooth.inspect_value t unit free).symm.trans event
      refine ⟨.ready (fun x ord => ?_) off,_,paid⟩
      obtain ⟨z,ez⟩ := eu x ord
      have no := TwoArmSmooth.find_stop t unit free miss x ord
      have high := four x ord
      omega
    | some ⟨v,P⟩ =>
      have same := TwoArmSmooth.scalar P W law
      let saved := a.pair P W law (fun H => pinned_minmax H hn hm) same unit
      have retained : a.live.card≤saved.live.card+2 := by
        have loss : saved.dead.card≤a.dead.card+2*1 := a.pair_dead P W law _ same unit
        have before := a.dead_live
        have after := saved.dead_live
        change saved.dead.card+saved.live.card=a.ids.card at after
        omega
      refine ⟨.next ⟨graph P,cap P,saved,rfl,retained,MixedTreeCredit.pair_score P,
        [P.neighbor (0,false),P.neighbor (0,true)],by simp,TwoArmSmooth.unit P unit,innerEuler P eu,
        ?_,CleanupMass.pair_le P,pair_drop P,SmoothForkCache.pair W law P [] cache,same,?_⟩,_,paid⟩
      · intro x ord
        rw [degree_at]; split <;> first | decide | exact four _ ord
      · intro s
        let read := readWithWork P s.paths
        let lifted := TwoArmSmooth.recover P hn hm (k:=k) ⟨s.paths,s.optimal⟩
        have bound := (PairRowsRead.read_work P hk s.paths s.positive unit s.optimal.1).trans (read_work basic)
        exact ⟨⟨read.1,lifted.property,read_positive P _ s.positive⟩,read.2,bound.trans_eq (by ring)⟩

end Multiflow.DoubleClique.Island.WarmCleanup
