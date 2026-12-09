import FixedTriangleDecision
import RoundedSharpWork

/-! The prescribed six-demand solver uses one rounded sharp-grid solve on the
active vertices of the augmented graph. It uses the same rows for the quota
test and, on success, for the routing returned on the original physical edges. -/
namespace Multiflow.DoubleClique.RoundedFixedTriangle

open Island GeneratorAssembly GeneratorChannels
open Multiflow.AlgorithmArithmeticSparse (Work)
open FixedTriangleDecision (Mode Routing recoverPrepBudget)
open private FixedTriangleDecision.capacities FixedTriangleDecision.capacities_eq
  FixedTriangleDecision.grid_pos FixedTriangleDecision.score FixedTriangleDecision.score_spec
  from FixedTriangleDecision

abbrev stemGraph (G : Instance) := Triangle.network (Stems.attach G)
abbrev view (G : Instance) := (ActiveTerminals.prepare (stemGraph G) 3 3).value

def capacities (G : Instance) : Fin (G.nE+6) → ℕ :=
  let data := FixedTriangleDecision.capacities G
  fun e => data[e]

theorem capacities_eq (G : Instance) : capacities G=(Stems.attach G).capacity :=
  FixedTriangleDecision.capacities_eq G

theorem red (G : Instance) : 0<(view G).red := by
  have := (ActiveTerminals.part_bounds (stemGraph G) 3 3).1
  change 3 ≤ (view G).red at this
  omega

theorem blue (G : Instance) : 0<(view G).blue := by
  have := (ActiveTerminals.part_bounds (stemGraph G) 3 3).2
  change 3 ≤ (view G).blue at this
  omega

theorem evenView (G : Instance) (h : G.JointEuler) : InnerEuler (view G).graph (capacities G) := by
  rw [capacities_eq]
  exact (view G).euler _ (Triangle.innerEuler_of_joint ((Stems.jointEuler_iff G).2 h))

structure MetricFor {G : Instance} (T : ActiveTerminals.View (stemGraph G))
    (c : Fin (G.nE+6) → ℕ) (k : ℕ) where
  rows : Counts T.graph
  ops : ℕ
  optimal : Optimal T.graph c (interpret k rows)
  short : rows.length≤5*(G.nE+6)^2
  paid : ops≤RoundedSharpWork.coefficient*SharpArityWork.rate (inputSize T.graph+1)

abbrev MetricResult (G : Instance) (k : ℕ) := MetricFor (view G) (capacities G) k

private def pack {G : Instance} {T : ActiveTerminals.View (stemGraph G)}
    {c : Fin (G.nE+6) → ℕ} {d k : ℕ} (den : d=k)
    (r : Work (RoundedCertifiedOutput.Solution T.graph c d))
    (checked : RoundedSharpWork.Certified (G:=T.graph) (k:=d) c r) : MetricFor T c k := by
  subst k
  exact ⟨r.value.rows,r.ops,checked.optimal,checked.paths,checked.work⟩

def backend {G : Instance} (mode : Mode G) (T : ActiveTerminals.View (stemGraph G))
    (ar : 3≤T.red) (ab : 3≤T.blue) (c : Fin (G.nE+6)→ℕ) (read : c=(Stems.attach G).capacity) :
    MetricFor T c mode.grid := by
  have hr : 0<T.red := by omega
  have hb : 0<T.blue := by omega
  have line : ¬T.red+T.blue≤3 := by omega
  have small : ¬min T.red T.blue≤2 := by omega
  cases mode with
  | general =>
    exact pack (T:=T) (c:=c) (by simp [denominators, Mode.grid, line, small])
      (RoundedSharpWork.general hr hb T.graph c) (RoundedSharpWork.both hr hb T.graph c).1
  | euler h =>
    have even : InnerEuler T.graph c := by
      rw [read]
      exact T.euler _ (Triangle.innerEuler_of_joint ((Stems.jointEuler_iff G).2 h))
    exact pack (T:=T) (c:=c) (by simp [denominators, Mode.grid, line, small])
      (RoundedSharpWork.euler hr hb T.graph c even) ((RoundedSharpWork.both hr hb T.graph c).2 even)

def metric (G : Instance) (mode : Mode G) : MetricResult G mode.grid :=
  let ar := ActiveTerminals.part_bounds (stemGraph G) 3 3
  let data := FixedTriangleDecision.capacities G
  let c := fun e : Fin (G.nE+6) => data[e]
  backend mode (view G) ar.1 ar.2 c (capacities_eq G)

private theorem pack_rows {G : Instance} {T : ActiveTerminals.View (stemGraph G)}
    {c : Fin (G.nE+6) → ℕ} {d k : ℕ} (den : d=k)
    (r : Work (RoundedCertifiedOutput.Solution T.graph c d))
    (checked : RoundedSharpWork.Certified (G:=T.graph) (k:=d) c r) :
    (pack den r checked).rows=r.value.rows ∧ (pack den r checked).ops=r.ops := by
  subst k
  exact ⟨rfl,rfl⟩

theorem metric_general_rows (G : Instance) :
    (metric G .general).rows=(RoundedSharpWork.general (red G) (blue G) (view G).graph (capacities G)).value.rows ∧
    (metric G .general).ops=(RoundedSharpWork.general (red G) (blue G) (view G).graph (capacities G)).ops := by
  unfold metric backend
  exact pack_rows _ _ _

theorem metric_euler_rows (G : Instance) (h : G.JointEuler) :
    (metric G (.euler h)).rows=(RoundedSharpWork.euler (red G) (blue G) (view G).graph (capacities G) (evenView G h)).value.rows ∧
    (metric G (.euler h)).ops=(RoundedSharpWork.euler (red G) (blue G) (view G).graph (capacities G) (evenView G h)).ops := by
  unfold metric backend
  exact pack_rows _ _ _

def passes (G : Instance) (k score : ℕ) : Bool :=
  decide ((4*(Commodity.all.map G.demand).sum)*k≤2*score)

def accepted (G : Instance) (mode : Mode G) (rows : Counts (view G).graph) : Bool :=
  passes G mode.grid (FixedTriangleDecision.score rows).value

private theorem quota_test {G : Instance} {k : ℕ} (T : ActiveTerminals.View (stemGraph G))
    (rows : Counts T.graph) : passes G k (FixedTriangleDecision.score rows).value =
      Triangle.fixedCheck G k (T.counts rows) := by
  simp only [passes, Triangle.fixedCheck, T.units_reward, (FixedTriangleDecision.score_spec rows).1]

structure Recovered (G : Instance) (k : ℕ) where
  routing : Routing G k
  ops : ℕ
  paid : ops≤recoverPrepBudget G.nE+3100*(G.nE+1)^4

def recover {G : Instance} {k : ℕ} (T : ActiveTerminals.View (stemGraph G))
    {c : Fin (G.nE+6)→ℕ} (read : c=(Stems.attach G).capacity) (r : MetricFor T c k)
    (pos : 0<k) (hit : passes G k (FixedTriangleDecision.score r.rows).value=true) : Recovered G k := by
  let old := T.restoreWithWork r.rows
  have oldEq : old.value=T.counts r.rows := (T.restoreWithWork_spec r.rows).1
  have opt : Optimal (stemGraph G) (Stems.attach G).capacity (interpret k old.value) := by
    rw [oldEq, ←read,T.interpret_eq]
    exact (T.optimal c _).2 r.optimal
  have test : Triangle.fixedCheck G k old.value=true := by
    rw [oldEq, ←quota_test]
    exact hit
  let tab := DoubleTrianglePhysicalRouting.prepareOriginal pos old.value opt test
  let paths := AlgorithmFlow.PhysicalPeel.shorten G tab.value.val
  refine ⟨⟨paths.value,?_,?_,paths.length⟩,old.ops+tab.ops+paths.ops,?_⟩
  · simpa only [tab.value.property] using paths.amount
  · simpa only [tab.value.property] using paths.load
  · apply Nat.add_le_add _ paths.bound
    apply Nat.add_le_add ((T.restoreWithWork_spec r.rows).2.trans (Nat.mul_le_mul_left _ r.short))
    apply (DoubleTrianglePhysicalRouting.prepareOriginal_bound pos old.value opt test).trans
    have bound : old.value.length≤5*(G.nE+6)^2 := by
      rw [oldEq]
      simpa only [ActiveTerminals.View.counts,List.length_map] using r.short
    gcongr

private def overhead (m : ℕ) :=
  8*(m+6)+512+(24*(2*m+19)^2+48*(2*m+19))+6*(5*(m+6)^2)+16

def budget (m : ℕ) :=
  overhead m+RoundedSharpWork.coefficient*SharpArityWork.rate (3*m+27)+
    recoverPrepBudget m+3100*(m+1)^4+4

private theorem setup_rate (G : Instance) :
    inputSize (view G).graph+1≤3*G.nE+27 := by
  have h := ActiveTerminals.size_bound (stemGraph G) 3 3
  change (view G).size≤2*(G.nE+6)+3+3 at h
  change 2+(view G).size+(G.nE+6)+1 ≤ _
  omega

structure Report (G : Instance) (k : ℕ) where
  answer : Option (Routing G k)
  ops : ℕ
  correct : answer.isSome=true ↔ G.FractionallyFeasible
  paid : ops≤budget G.nE

private def execute (G : Instance) (mode : Mode G) (i : Work (ActiveTerminals.View (stemGraph G)))
    (fixed : i=ActiveTerminals.prepare (stemGraph G) 3 3) (c : Fin (G.nE+6) → ℕ)
    (read : c=(Stems.attach G).capacity) (r : MetricFor i.value c mode.grid) : Report G mode.grid := by
  let T := i.value
  let bill := FixedTriangleDecision.score r.rows
  let base := 8*(G.nE+6)+512+i.ops+r.ops+bill.ops+16
  have oldOpt : Optimal (stemGraph G) (Stems.attach G).capacity (interpret mode.grid (T.counts r.rows)) := by
    rw [←read,T.interpret_eq]
    exact (T.optimal _ _).2 r.optimal
  have ok : passes G mode.grid bill.value=true ↔ G.FractionallyFeasible := by
    rw [show passes G mode.grid bill.value=Triangle.fixedCheck G mode.grid (T.counts r.rows) from quota_test T r.rows]
    exact Triangle.fixedCheck_iff G (FixedTriangleDecision.grid_pos mode) _ oldOpt
  have work : base≤overhead G.nE+RoundedSharpWork.coefficient*SharpArityWork.rate (3*G.nE+27) := by
    have prep := ActiveTerminals.prepare_ops (stemGraph G) 3 3
    rw [←fixed] at prep
    change i.ops ≤ 24*(2*(G.nE+6)+3+3+1)^2+8*(3+3)*(2*(G.nE+6)+3+3+1) at prep
    rw [show 2*(G.nE+6)+3+3+1=2*G.nE+19 by omega] at prep
    have dim : inputSize i.value.graph+1≤3*G.nE+27 := by rw [fixed]; exact setup_rate G
    have fee := r.paid.trans (Nat.mul_le_mul_left _ (SharpArityWork.rate_mono dim))
    have count := Nat.mul_le_mul_left 6 r.short
    have scan : bill.ops=6*r.rows.length := (FixedTriangleDecision.score_spec r.rows).2
    dsimp only [base,overhead]
    omega
  if h : passes G mode.grid bill.value=true then
    let result := recover T read r (FixedTriangleDecision.grid_pos mode) h
    exact ⟨some result.routing,base+result.ops+4,by simp [ok.mp h],by
      have bound := result.paid; unfold budget; omega⟩
  else
    have no : ¬G.FractionallyFeasible := fun feasible => h (ok.mpr feasible)
    exact ⟨none,base+1,by simp [no],by unfold budget; omega⟩

def solveFrom (G : Instance) (mode : Mode G) (r : MetricResult G mode.grid) : Report G mode.grid :=
  execute G mode (ActiveTerminals.prepare (stemGraph G) 3 3) rfl (capacities G) (capacities_eq G) r

def solveWithWork (G : Instance) (mode : Mode G) : Report G mode.grid :=
  let i := ActiveTerminals.prepare (stemGraph G) 3 3
  let data := FixedTriangleDecision.capacities G
  let c := fun e : Fin (G.nE+6) => data[e]
  let ar := ActiveTerminals.part_bounds (stemGraph G) 3 3
  let r := backend mode i.value ar.1 ar.2 c (capacities_eq G)
  execute G mode i rfl c (capacities_eq G) r

theorem solveWithWork_eq (G : Instance) (mode : Mode G) :
    solveWithWork G mode=solveFrom G mode (metric G mode) := rfl

theorem solveWithWork_accept (G : Instance) (mode : Mode G)
    (hit : accepted G mode (metric G mode).rows=true) :
    (solveWithWork G mode).answer=some ((recover (view G) (capacities_eq G)
      (metric G mode) (FixedTriangleDecision.grid_pos mode) hit).routing) := by
  rw [solveWithWork_eq]
  unfold solveFrom execute
  dsimp only
  unfold accepted at hit
  rw [dif_pos hit]

theorem solveWithWork_reject (G : Instance) (mode : Mode G)
    (miss : accepted G mode (metric G mode).rows=false) :
    (solveWithWork G mode).answer=none := by
  have h : ¬accepted G mode (metric G mode).rows=true := by rw [miss]; decide
  rw [solveWithWork_eq]
  unfold solveFrom execute
  dsimp only
  unfold accepted at h
  rw [dif_neg h]

theorem solve_iff (G : Instance) (mode : Mode G) :
    (solveWithWork G mode).answer.isSome=true ↔ G.FractionallyFeasible := (solveWithWork G mode).correct

def coefficient := 4800+RoundedSharpWork.coefficient

theorem budget_rate (m : ℕ) : budget m≤coefficient*SharpArityWork.rate (3*m+27) := by
  let N := 3*m+27
  have toN (x : ℕ) (h : x≤N) : x^4≤SharpArityWork.rate N :=
    (Nat.pow_le_pow_left h _).trans (SharpArityWork.quartic _)
  have head : overhead m≤256*N^4 := by unfold overhead N; ring_nf; omega
  have top := head.trans (Nat.mul_le_mul_left 256 (SharpArityWork.quartic N))
  have prep := (FixedTriangleDecision.recoverPrepBudget_quartic m).trans (Nat.mul_le_mul_left _ (toN _ (by dsimp [N]; omega)))
  have peel := Nat.mul_le_mul_left 3100 (toN (m+1) (by dsimp [N]; omega))
  have pos : 1≤SharpArityWork.rate N := by
    exact (show 1≤(m+1)^4 from Nat.pow_pos (by omega)).trans (toN _ (by dsimp [N]; omega))
  dsimp only [budget,coefficient]
  change overhead m+RoundedSharpWork.coefficient*SharpArityWork.rate N+recoverPrepBudget m+3100*(m+1)^4+4≤
    (4800+RoundedSharpWork.coefficient)*SharpArityWork.rate N
  rw [Nat.add_mul]
  omega

theorem solve_cost (G : Instance) (mode : Mode G) :
    (solveWithWork G mode).ops≤coefficient*SharpArityWork.rate (3*G.nE+27) :=
  (solveWithWork G mode).paid.trans (budget_rate G.nE)

end Multiflow.DoubleClique.RoundedFixedTriangle
