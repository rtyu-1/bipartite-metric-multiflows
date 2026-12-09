import Multiflow.Algorithm.Recursion.DoubleCliqueMixedMeasuredFrame
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateCall
import Multiflow.Complexity.Recursion.DoubleCliqueMixedTreeCredit

/-! Recursive convex accounting on the physical warm and component frames.
Only a smaller bridge shore can invoke another frame. The continuation
receives its actual rank and the failed-scan cache of its frontier. -/
namespace Multiflow.DoubleClique.Island.MixedSharp
open CutParity GeneratorAssembly AlgorithmArithmeticSparse LiveCore FrozenEdgeArchive
open BridgeMassOrder BridgeTreeCredit MixedTreeCredit BridgeGateQueue MixedMeasuredFrame ScopedFrozenBins
variable {n m : ℕ}

abbrev NextBelow (K Q b : ℕ) :=
  ∀ r : ℕ, r<b → ∀ q : ℕ, Solver r q (potential K Q r q)

abbrev ConnectedReader (root K Q : ℕ) :=
  ∀ {n m : ℕ} (_hn : 3≤n) (_hm : 3≤m) (b : ℕ), b≤root →
    (J : Network n m) → (z : Fin J.nE→ℕ) → (price : ℕ) → (data : FrozenInput J z price) →
    NoSleeves.NoDirect z →
    (∀u v, Ordinary J u → Ordinary J v → Relation.ReflTransGen (OrdinaryLink J z) u v) →
    score J z≤b → NextBelow K Q (score J z) →
    { out : Work (UnitCleanup.Rows J z 2) // ∀ D : ℕ, 1+J.nV+J.nE≤D → D≤20*(b+1) →
      LeafPrice Q K b (!data.cut.isEmpty) (score J z) out.ops }

private def continuation {root b : ℕ} {K Q : ℕ→ℕ} (reader : ConnectedReader root (K (root+1)) (Q (root+1)))
    (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (rank : score G c≤b) (top : b≤root) (next : NextBelow (K (root+1)) (Q (root+1)) b) :
    Leaves n m (ForkTagPotential.mass G c) (score G c) :=
  fun _H _d _base _old _mass lower J z price data nd reach _child below =>
    let cap := below.trans (lower.trans rank)
    let r := (reader hn hm b top J z price data nd reach cap
      (fun y small => next y (small.trans_le cap))).val
    ⟨⟨r.value.paths,r.value.optimal⟩,r.ops⟩

private theorem continuation_paid {root b D : ℕ} {K Q : ℕ→ℕ} (reader : ConnectedReader root (K (root+1)) (Q (root+1)))
    (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (rank : score G c≤b) (top : b≤root) (next : NextBelow (K (root+1)) (Q (root+1)) b)
    (size : D≤20*(b+1)) :
    ∀ H d base old lo cap, score H d≤b →
      PaidScore (continuation (K:=K) (Q:=Q) reader hn hm G c rank top next H d base old lo cap) (LeafPrice (Q (root+1)) (K (root+1)) b) D := by
  intro H d base old lo cap _ J z price data nd reach child below dim
  let hit := below.trans (cap.trans rank)
  let r := reader hn hm b top J z price data nd reach hit (fun y small => next y (small.trans_le hit))
  exact ⟨r.property D dim size,r.val.value.positive⟩

/-- A single run of the mixed frame recursion, with costs charged at its
actual entering queue length. The fuel is consumed only at a bridge. -/
def driveUsing (root : ℕ) (K Q : ℕ→ℕ) (reader : ConnectedReader root (K (root+1)) (Q (root+1))) (four : 4*Q (root+1)≤K (root+1))
    (scale : ∀ {S b}, S+20≤40*(b+1) → b≤root → 32*ScopedWarm.unitPrice S≤Q (root+1)*localPrice b) :
    (fuel : ℕ) → ∀ {n m : ℕ} (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ),
    UnitFour G c → (seed : Seed (by omega : 0<n) (by omega : 0<m) G c) →
    (b : ℕ) → score G c≤b → b≤root → b<fuel → 1+G.nV+11*G.nE≤20*(b+1) →
    { out : Work (UnitCleanup.Rows G c 2) // out.ops≤potential (K (root+1)) (Q (root+1)) b seed.vs.length }
  | 0,_,_,_,_,_,_,_,_,_,_,_,bad,_ => False.elim (by omega)
  | f+1,n,m,hn,hm,G,c,normal,seed,b,rank,top,short,width => by
    let S := 1+G.nV+11*G.nE
    let next : NextBelow (K (root+1)) (Q (root+1)) b := fun r smaller q => by
      intro a d ha hd J z u _ child eq fit pending
      let actual := driveUsing root K Q reader four scale f ha hd J z u child r
        eq.le (smaller.le.trans top) (by omega) fit
      exact ⟨actual.val,actual.property.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right (localPrice r) (Nat.mul_le_mul_left (Q (root+1)) pending)) _)⟩
    let leaves := continuation (K:=K) (Q:=Q) reader hn hm G c rank top next
    let room := ForkTagPotential.unit_bound G c normal.1
    let a := Archive.empty G c
    let ph : 2≤n := by omega
    let pm : 2≤m := by omega
    let r := MixedMeasuredFrame.run ph pm S G c seed.vs a normal seed.base seed.cost seed.cache room leaves
    have span : S+20≤40*(b+1) := by dsimp only [S];omega
    exact ⟨r,MixedMeasuredFrame.run_work ph pm S G c seed.vs a normal seed.base seed.cost seed.cache room
      leaves b (Q (root+1)) (K (root+1)) rank (scale span top) four (continuation_paid (K:=K) (Q:=Q) reader hn hm G c rank top next width)⟩

end Multiflow.DoubleClique.Island.MixedSharp
