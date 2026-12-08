import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveFrozenEmpty
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitCleanup
import Multiflow.Algorithm.UnitReduction.DoubleCliqueDirectPeelWork

/-! Run a connected empty-cut solver at its own number of active endpoints.
Three names of each color are kept for the classified double-clique theorem. -/
namespace Multiflow.DoubleClique.Island.ActiveEmptySolve
open GeneratorAssembly AlgorithmArithmeticSparse OptimizedPricing LiveCore CutParity UnitCleanup
open BridgeMassOrder (score)
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

abbrev Reach (G : Network n m) (c : Fin G.nE→ℕ) := ∀u v,Ordinary G u → Ordinary G v →
  Relation.ReflTransGen (OrdinaryLink G c) u v

def overhead (G : Network n m) := 24*(2*G.nE+7)^2+8*(n+m)*(2*G.nE+7)+22*G.nE+2

theorem overhead_le (G : Network n m) (U : ℕ) (slots : G.nE+1≤U) (names : n+m≤U) :
    overhead G≤1300*(G.nE+1)*U := by
  let k := G.nE+1
  have x : 2*G.nE+7≤7*k := by dsimp [k];omega
  have y : 2*G.nE+7≤7*U := x.trans (Nat.mul_le_mul_left 7 slots)
  have square : (2*G.nE+7)^2≤(7*k)*(7*U) := by simpa [pow_two] using Nat.mul_le_mul x y
  have term := Nat.mul_le_mul names x
  have pos : 0<U := by omega
  have keep : k≤k*U := Nat.le_mul_of_pos_right _ pos
  change 24*(2*G.nE+7)^2+8*(n+m)*(2*G.nE+7)+22*G.nE+2≤1300*k*U
  have bulk : 22*G.nE+2≤24*k := by dsimp [k];omega
  nlinarith only [square,term,bulk,keep,Nat.zero_le (k*U)]

theorem overhead_live (G : Network n m) (U : ℕ) (live : 0<G.nE) (slots : G.nE+1≤U) (names : n+m≤U) :
    overhead G≤2600*G.nE*U :=
  (overhead_le G U slots names).trans (Nat.mul_le_mul_right U (by omega))

abbrev Solver (rank budget : ℕ) := ∀ {a b : ℕ},3≤a → 3≤b →
  (H : Network a b) → (d : Fin H.nE→ℕ) → (price : ℕ) → (data : FrozenInput H d price) →
  NoSleeves.NoDirect d → Reach H d → data.cut=[] → score H d=rank → 1+H.nV+11*H.nE≤20*(rank+1) →
  {out : Work (Rows H d 2) // out.ops≤budget}

def measuredDeferred (hn : 3≤n) (hm : 3≤m) (price : ℕ) (data : FrozenInput G c price)
    (nodirect : NoSleeves.NoDirect c) (connected : Reach G c) (empty : data.cut=[])
    (limit : Unit → ℕ) (solve : Solver (score G c) (limit ())) :
    {out : Work (Rows G c 2) // out.ops≤overhead G+(limit ())} := by
  let prep := ActiveTerminals.prepare G 3 3
  let T := prep.value
  have lo : 3≤T.red ∧ 3≤T.blue := by
    simpa only [Nat.min_eq_left hn,Nat.min_eq_left hm] using ActiveTerminals.part_bounds G 3 3
  let reduced := T.emptyInput (by omega : 0<n) (by omega : 0<m) (by omega) (by omega) data empty
  have reach : Reach T.graph c := fun u v hu hv => T.compactReach u v
    (connected _ _ ((T.ordinary _).mp hu) ((T.ordinary _).mp hv))
  have width : T.graph.nV≤2*G.nE+6 := by simpa using ActiveTerminals.size_bound G 3 3
  have count : (∑ e,c e)=G.nE := by simp [data.one]
  have fit : 1+T.graph.nV+11*T.graph.nE≤20*(score G c+1) := by
    change 1+T.graph.nV+11*G.nE≤20*(2*ordinaryMass G c+(∑ e,c e)+1)
    omega
  let out := solve lo.1 lo.2 T.graph c price reduced (T.noDirect nodirect) reach rfl (T.physicalScore c) fit
  let rows := out.val.value
  let back : Rows G c 2 :=
    ⟨T.counts rows.paths,(T.recover c ⟨rows.paths,rows.optimal⟩).property,by
      intro z mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      exact rows.positive a ha⟩
  let restore := DirectWork.restoreCharge rows.paths
  refine ⟨⟨back,prep.ops+out.val.ops+restore⟩,?_⟩
  have start : prep.ops≤24*(2*G.nE+7)^2+8*(n+m)*(2*G.nE+7) := by
    simpa using ActiveTerminals.prepare_ops G 3 3
  have read : restore≤22*G.nE+2 := by
    have h := DirectWork.restoreCharge_le (by decide : 0<2) rows.paths rows.positive data.normal.1 rows.optimal.1
    change restore≤11*(2*G.nE)+2 at h
    omega
  have charged := out.property
  change prep.ops+out.val.ops+restore≤overhead G+(limit ())
  unfold overhead;omega

/-- Run the active projection with a numeric operation bound. -/
def measured (hn : 3≤n) (hm : 3≤m) (price : ℕ) (data : FrozenInput G c price)
    (nodirect : NoSleeves.NoDirect c) (connected : Reach G c) (empty : data.cut=[])
    (budget : ℕ) (solve : Solver (score G c) budget) :
    {out : Work (Rows G c 2) // out.ops≤overhead G+budget} :=
  measuredDeferred hn hm price data nodirect connected empty (fun _ => budget) solve

end Multiflow.DoubleClique.Island.ActiveEmptySolve
