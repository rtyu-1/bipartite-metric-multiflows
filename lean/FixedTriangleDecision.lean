import AlgorithmMixedSharp
import Multiflow.Results.Fractionality.ReleaseCorollaries
import Multiflow.Algorithm.Certificates.DoubleCliqueChargedRows
import Multiflow.Algorithm.Certificates.DoubleCliqueLargeReturnedRows
import Multiflow.Results.FixedDemands.DoubleTriangleRestoreWork
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalCheck
import Multiflow.Results.FixedDemands.DoubleTriangleEdgeRate
import Multiflow.Results.FixedDemands.DoubleTrianglePhysicalRouting
import Multiflow.Results.FixedDemands.DoubleTrianglePeelWork

/-! Decide the six prescribed demands with one measured metric solve. Work
is in the release's arithmetic model with indexed input. The final integer
test reads the compact metric paths directly and never expands a path's
multiplicity. A short routing on the original edges is certified to exist
when the test succeeds. The optional routing entry consumes the same
answer and returns a concrete short stock on the original edges. -/
namespace Multiflow.DoubleClique.FixedTriangleDecision

open AlgorithmFinal ClassifiedOriginal Island GeneratorAssembly
open Multiflow.AlgorithmArithmeticSparse (Work)

private abbrev stemGraph (G : Instance) := Triangle.network (Stems.attach G)
private abbrev compact (G : Instance) := ActiveTerminals.prepare (stemGraph G) 3 3

/-- Materialise the edge capacities once. The six private stems only access
the six indexed demands; original edge numbers stay in the first block. -/
private def capacities (G : Instance) : Vector ℕ (G.nE+6) :=
  let stems := Vector.ofFn (Stems.taggedDegree G.demand)
  Vector.ofFn (Fin.addCases G.capacity (fun i : Fin 6 => stems[i]))

private theorem capacities_eq (G : Instance) :
    (fun e : Fin (G.nE+6) => (capacities G)[e]) = (Stems.attach G).capacity := by
  funext e
  simp only [capacities,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,Stems.attach,Stems.demandDegree_site]

inductive Mode (G : Instance)
  | general
  | euler (even : G.JointEuler)

def Mode.grid {G : Instance} : Mode G → ℕ
  | .general => 4
  | .euler _ => 2

private theorem grid_pos {G : Instance} (mode : Mode G) : 0<mode.grid := by
  cases mode <;> simp [Mode.grid]

private def metric {G : Instance} (mode : Mode G) (T : ActiveTerminals.View (stemGraph G))
    (hr : 0<T.red) (hb : 0<T.blue) (c : Fin (G.nE+6) → ℕ)
    (read : c=(Stems.attach G).capacity) : Report T.graph c mode.grid :=
  match mode with
  | .general => generalStrongReport hr hb T.graph c
  | .euler even => eulerStrongReport hr hb T.graph c (by
      rw [read]
      exact T.euler _ (Triangle.innerEuler_of_joint ((Stems.jointEuler_iff G).2 even)))

private theorem metric_work {G : Instance} (mode : Mode G) (T : ActiveTerminals.View (stemGraph G))
    (hr : 0<T.red) (hb : 0<T.blue) (c : Fin (G.nE+6) → ℕ) (read : c=(Stems.attach G).capacity) :
    let out := metric mode T hr hb c read
    out.answer.val.length≤out.toCharges.ops ∧ out.toCharges.ops≤totalBudget strongUnitCoefficient 4 T.graph := by
  cases mode with
  | general => exact ⟨ChargedRows.general (unitStrongReport hr hb) T.graph c,
      generalStrongReport_work hr hb T.graph c⟩
  | euler even => exact ⟨ChargedRows.euler (unitStrongReport hr hb) T.graph c _,
      eulerStrongReport_work hr hb T.graph c _⟩

private theorem metric_rows {G : Instance} (mode : Mode G) (T : ActiveTerminals.View (stemGraph G))
    (hr : 0<T.red) (hb : 0<T.blue) (c : Fin (G.nE+6) → ℕ) (read : c=(Stems.attach G).capacity) :
    (metric mode T hr hb c read).answer.val.length ≤ 5*(G.nE+6)^2 := by
  cases mode with
  | general => exact GeneratorReturnedRows.charged_general (G:=T.graph) hr hb (unitStrongReport hr hb) c
  | euler even => exact GeneratorReturnedRows.charged_euler (G:=T.graph) hr hb (unitStrongReport hr hb) c _

private def score {r s : ℕ} {H : Network r s} : Counts H → Work ℕ
  | [] => ⟨0,0⟩
  | (p,w)::ps =>
    let tail := score ps
    ⟨dist p.src p.dst*w+tail.value,tail.ops+6⟩

private theorem score_spec {r s : ℕ} {H : Network r s} (ps : Counts H) :
    (score ps).value=RawPaths.rewardUnits ps ∧ (score ps).ops=6*ps.length := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ps ih =>
    rcases a with ⟨p,w⟩
    refine ⟨congrArg (dist p.src p.dst*w+·) ih.1,?_⟩
    change (score ps).ops+6=6*(ps.length+1)
    rw [ih.2,Nat.mul_succ]

/-- The only vertex parameter in the metric budget is bounded by 3m+27
even if the original input declares arbitrarily many isolated vertices. -/
def edgeBudget (m : ℕ) : ℕ :=
  let N := 3*m+27
  let prep := 24*(2*m+19)^2 + 48*(2*m+19)
  8*(m+6)+512 + prep +
    7*(totalCoefficient strongUnitCoefficient 4*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11)) + 16

private theorem compact_budget (G : Instance) :
    let t := compact G
    8*(G.nE+6)+512 + t.ops + 7*totalBudget strongUnitCoefficient 4 t.value.graph + 16 ≤
      edgeBudget G.nE := by
  let E := G.nE
  let T := (compact G).value
  let N := 3*E+27
  have h := ActiveTerminals.size_bound (stemGraph G) 3 3
  change T.size≤2*(E+6)+3+3 at h
  have roof : 3+T.graph.nV+T.graph.nE≤N := by
    change 3+T.size+(E+6)≤3*E+27
    omega
  have prep := ActiveTerminals.prepare_ops (stemGraph G) 3 3
  change (compact G).ops≤24*(2*(E+6)+3+3+1)^2+8*(3+3)*(2*(E+6)+3+3+1) at prep
  have bound : totalBudget strongUnitCoefficient 4 T.graph ≤
      totalCoefficient strongUnitCoefficient 4*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11) := by
    change _*( (3+T.graph.nV+T.graph.nE)^4*((3+T.graph.nV+T.graph.nE).sqrt+1)*
      (1+Nat.clog 2 (3+T.graph.nV+T.graph.nE))^11) ≤ _
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left roof _) (Nat.add_le_add_right (Nat.sqrt_le_sqrt roof) 1))
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 roof) 1) _))
  rw [show 2*(E+6)+3+3+1=2*E+19 by omega] at prep
  change 8*(E+6)+512+(compact G).ops+7*totalBudget strongUnitCoefficient 4 T.graph+16 ≤ _
  unfold edgeBudget
  change _ ≤ 8*(E+6)+512+(24*(2*E+19)^2+48*(2*E+19))+
    7*(totalCoefficient strongUnitCoefficient 4*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11))+16
  omega

structure Decision (G : Instance) (k : ℕ) where
  yes : Bool
  ops : ℕ
  correct : yes=true ↔ G.FractionallyFeasible
  paid : ops≤edgeBudget G.nE
  short : yes=true → ∃ P : NatStock G, (∀ j,P.amount j=k*G.demand j) ∧
    (∀ e,P.load e≤k*G.capacity e) ∧ P.length≤12*G.nE
  rows : Unit → Work (Counts (Triangle.network (Stems.attach G)))
  optimal : Optimal _ (Stems.attach G).capacity (interpret k (rows ()).value)
  test : yes=Triangle.fixedCheck G k (rows ()).value
  rowCount : (rows ()).value.length≤5*(G.nE+6)^2
  restoreCost : (rows ()).ops≤(3*(G.nE+6)+8)*(5*(G.nE+6)^2)

/-- The decision and its cost use the same compact solver output. The bound
allocates eight operations per capacity and a fixed allowance for the
six six-term stem sums. The terminal quota scan and final products and
comparison use the final sixteen-operation allowance. -/
def run (G : Instance) (mode : Mode G) : Decision G mode.grid := by
  let i := compact G
  let T := i.value
  have arities := ActiveTerminals.part_bounds (stemGraph G) 3 3
  have hr : 0<T.red := by have h : 3≤T.red := arities.1; omega
  have hb : 0<T.blue := by have h : 3≤T.blue := arities.2; omega
  let data := capacities G
  let c := fun e : Fin (G.nE+6) => data[e]
  have read : c=(Stems.attach G).capacity := capacities_eq G
  let r := metric mode T hr hb c read
  let bill := score r.answer.val
  let yes := decide ((4*(Commodity.all.map G.demand).sum)*mode.grid ≤ 2*bill.value)
  let ops := 8*(G.nE+6)+512+i.ops+r.toCharges.ops+bill.ops+16
  let ps := T.counts r.answer.val
  have hit : yes = Triangle.fixedCheck G mode.grid ps := by
    simp only [yes,Triangle.fixedCheck,ps,T.units_reward,bill,(score_spec r.answer.val).1]
  have opt : Optimal (stemGraph G) (Stems.attach G).capacity (interpret mode.grid ps) := by
    rw [←read,T.interpret_eq]
    exact (T.optimal c _).2 r.answer.property.1
  have ok := Triangle.fixedCheck_iff G (grid_pos mode) ps opt
  let lift := fun (_ : Unit) => T.restoreWithWork r.answer.val
  have restored : (lift ()).value=ps := (T.restoreWithWork_spec r.answer.val).1
  have count := metric_rows mode T hr hb c read
  change r.answer.val.length≤5*(G.nE+6)^2 at count
  refine ⟨yes,ops,by rw [hit]; exact ok,?_,?_,lift,by rw [restored]; exact opt,
    by rw [restored]; exact hit,?_,?_⟩
  · obtain ⟨rows,work⟩ := metric_work mode T hr hb c read
    change r.answer.val.length≤r.toCharges.ops at rows
    change r.toCharges.ops≤totalBudget strongUnitCoefficient 4 T.graph at work
    have cost := (score_spec r.answer.val).2
    have budget := compact_budget G
    change 8*(G.nE+6)+512+i.ops+7*totalBudget strongUnitCoefficient 4 T.graph+16≤edgeBudget G.nE at budget
    change 8*(G.nE+6)+512+i.ops+r.toCharges.ops+(score r.answer.val).ops+16≤edgeBudget G.nE
    omega
  · intro accepted
    rw [hit] at accepted
    have feasible := ok.mp accepted
    exact Triangle.fixed_short_of_metric (grid_pos mode) _ opt
      (grid_interpret mode.grid (grid_pos mode) ps)
      ((Triangle.fixed_feasible_iff_metric_optimum G _ opt).1 feasible)
  · rw [restored]
    simpa only [ps,ActiveTerminals.View.counts,List.length_map] using count
  · exact (T.restoreWithWork_spec r.answer.val).2.trans (Nat.mul_le_mul_left _ count)

/-- Cost of restoring all old vertices, reading the private stems and
building the six directed tables on the original physical edge numbers. -/
def recoverPrepBudget (m : ℕ) : ℕ :=
  let Z := 5*(m+6)^2
  (3*(m+6)+8)*Z + ((16*m+58)*Z + 6*(m*(2*((4*m+2)*Z)+4)+2))

theorem recoverPrepBudget_quartic (m : ℕ) : recoverPrepBudget m≤1024*(m+7)^4 := by
  unfold recoverPrepBudget
  ring_nf
  omega

/-- The discrete nine-halves factor on the physical edge parameter. -/
def edgeRate (m : ℕ) : ℕ := FixedTriangleRate.units (3*m+27)

private theorem fourth_le_rate (m : ℕ) : (3*m+27)^4≤edgeRate m :=
  FixedTriangleRate.fourth_le_units _

theorem edgeBudget_rate (m : ℕ) : edgeBudget m≤(128+7*totalCoefficient strongUnitCoefficient 4)*edgeRate m := by
  have prep : 8*(m+6)+512+(24*(2*m+19)^2+48*(2*m+19))+16≤128*(3*m+27)^4 := by
    ring_nf
    omega
  have limit := prep.trans (Nat.mul_le_mul_left 128 (fourth_le_rate m))
  unfold edgeBudget
  change _ ≤ (128+7*totalCoefficient strongUnitCoefficient 4)*edgeRate m
  rw [Nat.add_mul]
  change 8*(m+6)+512+(24*(2*m+19)^2+48*(2*m+19))+
    7*(totalCoefficient strongUnitCoefficient 4*edgeRate m)+16≤_
  rw [←Nat.mul_assoc 7]
  omega

private def point {G : Instance} {k : ℕ} (d : Decision G k) (pos : 0<k) (h : d.yes=true) :
    Work {f : AlgorithmFlow.ArcPoint G // f.denominator=k} :=
  let rows := d.rows ()
  let tab := DoubleTrianglePhysicalRouting.prepareOriginal pos rows.value d.optimal (d.test ▸ h)
  ⟨tab.value,rows.ops+tab.ops⟩

private theorem point_bound {G : Instance} {k : ℕ} (d : Decision G k) (pos : 0<k) (h : d.yes=true) :
    (point d pos h).ops≤recoverPrepBudget G.nE := by
  apply Nat.add_le_add d.restoreCost
  apply (DoubleTrianglePhysicalRouting.prepareOriginal_bound pos _ d.optimal (d.test ▸ h)).trans
  gcongr <;> exact d.rowCount

def fullBudget (m : ℕ) := edgeBudget m+recoverPrepBudget m+3100*(m+1)^4+4

theorem fullBudget_rate (m : ℕ) :
    fullBudget m≤(4256+7*totalCoefficient strongUnitCoefficient 4)*edgeRate m := by
  have decision := edgeBudget_rate m
  have q : (m+7)^4≤edgeRate m :=
    (Nat.pow_le_pow_left (by omega : m+7≤3*m+27) 4).trans (fourth_le_rate m)
  have p : (m+1)^4≤edgeRate m :=
    (Nat.pow_le_pow_left (by omega : m+1≤3*m+27) 4).trans (fourth_le_rate m)
  have positive : 1 ≤ (m+1)^4 := Nat.pow_pos (Nat.succ_pos m)
  have small : 1 ≤ edgeRate m := Nat.le_trans positive p
  have tables := (recoverPrepBudget_quartic m).trans (Nat.mul_le_mul_left 1024 q)
  have peel := Nat.mul_le_mul_left 3100 p
  have spare := Nat.mul_le_mul_left 4 small
  unfold fullBudget
  rw [Nat.add_mul] at decision ⊢
  omega

abbrev Routing (G : Instance) (k : ℕ) :=
  {P : NatStock G // (∀j,P.amount j=k*G.demand j) ∧
    (∀e,P.load e≤k*G.capacity e) ∧ P.length≤12*G.nE}

structure RoutingReport (G : Instance) (k : ℕ) where
  answer : Option (Routing G k)
  ops : ℕ
  correct : answer.isSome=true ↔ G.FractionallyFeasible
  paid : ops≤fullBudget G.nE

/-- A single metric solve supplies the decision, the original physical
paths and the observed arithmetic charges for both. Rejected inputs
skip vertex restoration, directed-count tabulation and decomposition. -/
def solveWithWork (G : Instance) (mode : Mode G) : RoutingReport G mode.grid := by
  let d := run G mode
  if h : d.yes=true then
    let f := point d (grid_pos mode) h
    let physical := AlgorithmFlow.PhysicalPeel.shorten G f.value.val
    let out : Routing G mode.grid := ⟨physical.value,
      by simpa only [f.value.property] using physical.amount,
      by simpa only [f.value.property] using physical.load,physical.length⟩
    have yes := d.correct.mp h
    refine ⟨some out,d.ops+f.ops+physical.ops+4,by simp [yes],?_⟩
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add d.paid (point_bound d (grid_pos mode) h)) physical.bound) 4
  else
    have no : ¬G.FractionallyFeasible := fun feasible => h (d.correct.mpr feasible)
    exact ⟨none,d.ops+1,by simp [no],by have bound := d.paid; unfold fullBudget; omega⟩

def solve (G : Instance) (mode : Mode G) : Option (Routing G mode.grid) :=
  (solveWithWork G mode).answer

theorem solve_iff (G : Instance) (mode : Mode G) :
    (solve G mode).isSome=true ↔ G.FractionallyFeasible := (solveWithWork G mode).correct

theorem solve_cost (G : Instance) (mode : Mode G) :
    (solveWithWork G mode).ops≤(4256+7*totalCoefficient strongUnitCoefficient 4)*edgeRate G.nE :=
  (solveWithWork G mode).paid.trans (fullBudget_rate G.nE)

end Multiflow.DoubleClique.FixedTriangleDecision
