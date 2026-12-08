import Multiflow.Optimization.FlowRecovery.DoubleCliqueCompactRepairBudget
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseCoefficients
import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisRead
import Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend

/-! Exact primal and dual certificates for the original capacities, using
the sparse bounded-coefficient system of an optimal physical label. The
right-hand side only enters exact rational and integer arithmetic. -/
namespace Multiflow.DoubleClique.StrongOriginalBackend
open CompactTightSystem Island Island.EdgePriceQuery AlgorithmArithmeticCG GeneratorAssembly
variable {n m : ℕ} {G : Network n m}

private theorem cast_rhs (c : E G → ℕ) :
    (fun i => (CompactTightRead.rhs G c i : ℚ)) = target G c := by
  funext i
  unfold CompactTightRead.rhs target
  cases (rowNumber G).symm i <;> rfl

def budgetAtLabel (G : Network n m) (nz : ℕ) :=
  StrongFeasibility.sparseRhsBudget (rowCount G) (colCount G) nz 1 +
    64*(1+rowCount G+colCount G)^4 + CompactBasisRead.decodeBudget G

/-- Solve on a supplied optimal label. Its optimality proof is erased and
is used only to discharge the existence hypothesis for sign repair. -/
def atStoredLabel (hn : 0<n) (hm : 0<m) (c : E G → ℕ) (f : Pinned G) (best : f∈minimizers G c)
    (t : SparseCoefficients.Table (rowCount G) (colCount G)) (actual : t=SparseCoefficients.compact hn f) :
    BoundedWork {a : Answer G // a.check c=true} (budgetAtLabel G t.cells.length) := by
  let C := t.coeff
  let cells := t.cells
  have same : C=matrix hn f := by
    dsimp only [C]; rw [actual]; exact SparseCoefficients.compact_coeff hn f
  have sparse : KernelSnap.rational C = AlgorithmArithmetic.InitialCentral.SparseNewton.matrix cells := by
    dsimp only [cells]; rw [same,actual]; exact (SparseCoefficients.compact_matrix hn f).symm
  have small (e j) : |C e j|≤1 := same ▸ entry_bound hn f _ _
  let b := Vector.ofFn (CompactTightRead.rhs G c)
  have read (i : Fin (rowCount G)) : b[i]=CompactTightRead.rhs G c i := Vector.getElem_ofFn i.isLt
  have feasibleB : ∃ z, (KernelSnap.rational C).mulVec z = (fun i : Fin (rowCount G) => (b[i]:ℚ)) ∧ ∀ i, 0≤z i := by
    obtain ⟨z,nn,ok⟩ := feasible hn hm c f best
    refine ⟨z,?_,nn⟩
    rw [same]; simpa only [read,cast_rhs] using ok
  let signed := StrongFeasibility.sparseRhs C cells sparse 1 small (fun i : Fin (rowCount G) => (b[i]:ℚ)) feasibleB
  let z := signed.value
  let enc := CompactBasisWeights.encode C (fun i : Fin (rowCount G) => b[i]) z.point z.affine z.nonnegative
  have fixed : (fun i : Fin (rowCount G) => b[i]) = CompactTightRead.rhs G c := funext read
  let dec := CompactBasisRead.certified C same (fixed ▸ enc.val.value)
  exact ⟨dec.value,signed.ops+enc.val.ops+dec.ops,
    Nat.add_le_add (Nat.add_le_add signed.ops_le enc.property) dec.ops_le⟩

structure Report (G : Network n m) (c : E G → ℕ) where
  answer : Answer G
  checked : answer.check c = true
  rankOps : ℕ
  setupOps : ℕ
  compactOps : ℕ
  nz : ℕ
  nnz_le : nz ≤ 3*colCount G
  rank_le : rankOps ≤ 9000000788*(1+G.nV+G.nE)^4*(1+Nat.clog 2 (1+G.nV+G.nE))^4
  setup_le : setupOps ≤ SparseCoefficients.compactSetupBudget G
  compact_le : compactOps ≤ budgetAtLabel G nz

/-- One original rank search and one sparse feasibility solve suffice for
every pair of nonempty terminal parts, for unrestricted capacities. -/
def solveCertified (hn : 0<n) (hm : 0<m) (c : E G → ℕ) : Report G c := by
  let p := OriginalPrimalPricing.prices hn hm c
  let f := p.label.val
  let setup := SparseCoefficients.compactMeasured hn f
  let t := setup.value
  let result := atStoredLabel hn hm c f p.label.property t rfl
  exact ⟨result.value.val,result.value.property,p.oracleOps+p.projectionOps+p.stepOps,setup.ops,result.ops,
    t.cells.length,SparseCoefficients.compact_length hn f,
    OriginalPrimalPricing.prices_work hn hm c,SparseCoefficients.compact_ops hn f,result.ops_le⟩

def Report.ops {c : E G → ℕ} (out : Report G c) := out.rankOps+out.setupOps+out.compactOps

/-- Capacity-independent cost of constructing the rational physical
optimum and its checker-ready certificate, with both terminal parts
nonempty. The bound includes original pricing, cached coefficient
construction, sparse sign repair, integer serialization, and path recovery. -/
theorem solve_work (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let a := solveCertified hn hm c
    a.answer.check c = true ∧ a.ops ≤ 161000000000000000000*s^4*(s.sqrt+1)*L^6 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let a := solveCertified hn hm c
  refine ⟨a.checked,?_⟩
  have rank := a.rank_le
  have setup := a.setup_le.trans (SparseCoefficients.compactSetupBudget_poly G)
  have sys := CompactRepairBudget.compact_rhs G a.nz a.nnz_le
  have basis := CompactRepairBudget.encoding G
  have read := CompactBasisRead.decodeBudget_graph G
  have compact := a.compact_le.trans (Nat.add_le_add (Nat.add_le_add sys basis) read)
  let u := s^4*(s.sqrt+1)*L^6
  have sp : 0<s := by dsimp [s];omega
  have lp : 0<L := by dsimp [L];omega
  have grow : s^4*L^4 ≤ u := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
    (Nat.pow_le_pow_right lp (by decide))
  have low : s^3*L^3 ≤ s^4*L^4 := Nat.mul_le_mul (Nat.pow_le_pow_right sp (by decide)) (Nat.pow_le_pow_right lp (by decide))
  change a.rankOps ≤ 9000000788*s^4*L^4 at rank
  change a.setupOps ≤ 5000*s^4*L^4 at setup
  change a.compactOps ≤ 160000000000000000000*s^4*(s.sqrt+1)*L^6 + 6400000000*s^4*L^4 + 1024000*s^3*L^3 at compact
  change a.rankOps+a.setupOps+a.compactOps ≤ 161000000000000000000*s^4*(s.sqrt+1)*L^6
  dsimp only [u] at grow
  nlinarith only [rank,setup,compact,grow,low,Nat.zero_le (s^4*(s.sqrt+1)*L^6)]

/-- The rows recovered by parsing this very certificate solve the original
real multiflow problem, with the same arithmetic bound. -/
theorem optimal_work (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let out := solveCertified hn hm c
    (∃ ps : Counts G, RawPaths.parse G out.answer.paths = some ps ∧
      Optimal G c (interpret out.answer.pathDen ps) ∧
      (out.answer.doubled:ℝ) = 2*value (interpret out.answer.pathDen ps)) ∧
      out.ops ≤ 161000000000000000000*s^4*(s.sqrt+1)*L^6 := by
  let out := solveCertified hn hm c
  obtain ⟨ok,bill⟩ := solve_work hn hm c
  have checked := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨ps,parsed,opt,_⟩ := OutputCheck.check_sound G c _ _ _ _ checked
  exact ⟨⟨ps,parsed,opt,out.answer.value_eq c ok _ opt⟩,bill⟩

end Multiflow.DoubleClique.StrongOriginalBackend
