import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedGridReply
import Multiflow.Optimization.Rounding.DoubleCliqueRepairComparisonGrid
import Multiflow.Complexity.Registers.DoubleCliqueFinalOutputBits
import Multiflow.Optimization.Pricing.DoubleCliqueZeroPricingQuery

/-! An original-input grid solver with the rounded price oracle as its
opening. The chosen label is the one used to construct the tight system,
and its certified paths feed the grid test and the generator assembly.

Every auxiliary call in the original compact tight-system solve uses
rounded phase I, a cached orthogonal projector and a shared comparison grid. The generator pieces use the supplied unit solver, whose
recursive calls are independent of these two replacements. -/
namespace Multiflow.DoubleClique.RoundedOriginalSolver

open ClassifiedOriginal GeneratorAssembly Island Island.EdgePriceQuery
open OptimizedPricing SparseCapacityReduction
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open private assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private edge_bits from Multiflow.Complexity.Registers.DoubleCliqueFinalOutputBits
open private size_of_grid_count from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
variable {n m : ℕ} {G : Network n m}

open CompactTightSystem
open private cast_rhs from Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend

/-- Nonnegative coefficients for the tight system on a stored label. The basis
encoder consumes the point of this answer. -/
def storedRepair (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (label : {f : Pinned G // f ∈ minimizers G c})
    (t : SparseCoefficients.Table (rowCount G) (colCount G))
    (stored : t = SparseCoefficients.compact hn label.val)
    (b : Vector ℕ (rowCount G))
    (read : ∀ i : Fin (rowCount G), b[i] = CompactTightRead.rhs G c i)
    (phaseOne : RepairWithAuxiliary.Oracle t.cells) :
    SignProtection.Answer (KernelSnap.rational t.coeff)
      (fun i : Fin (rowCount G) => (b[i]:ℚ)) (colCount G) := by
  let C := t.coeff
  have same : C = matrix hn label.val := by
    dsimp only [C]; rw [stored]; exact SparseCoefficients.compact_coeff hn label.val
  have sparse : KernelSnap.rational C = AlgorithmArithmetic.InitialCentral.SparseNewton.matrix t.cells := by
    rw [same,stored]; exact (SparseCoefficients.compact_matrix hn label.val).symm
  have small (i j) : |C i j| ≤ 1 := same ▸ entry_bound hn label.val _ _
  have existsPoint : ∃ z, (KernelSnap.rational C).mulVec z = (fun i : Fin (rowCount G) => (b[i]:ℚ)) ∧
      ∀ i, 0 ≤ z i := by
    obtain ⟨z,nn,eqn⟩ := feasible hn hm c label.val label.property
    refine ⟨z,?_,nn⟩
    rw [same]; simpa only [read,cast_rhs] using eqn
  exact RepairWithAuxiliary.solveRhs C t.cells sparse 1 small
    (fun i : Fin (rowCount G) => (b[i]:ℚ)) existsPoint phaseOne

/-- Solve the compact equations on the stored label. The supplied phase-I
routine is invoked at the sign-repair trials. The resulting nonnegative
vector is the input to the original basis encoder and physical decoder. -/
def atStoredLabelWith (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (label : {f : Pinned G // f ∈ minimizers G c})
    (t : SparseCoefficients.Table (rowCount G) (colCount G))
    (stored : t = SparseCoefficients.compact hn label.val)
    (phaseOne : RepairWithAuxiliary.Oracle t.cells) : {a : Answer G // a.check c = true} := by
  let C := t.coeff
  have same : C = matrix hn label.val := by
    dsimp only [C]; rw [stored]; exact SparseCoefficients.compact_coeff hn label.val
  let b := Vector.ofFn (CompactTightRead.rhs G c)
  have read (i : Fin (rowCount G)) : b[i] = CompactTightRead.rhs G c i := Vector.getElem_ofFn i.isLt
  let z := storedRepair hn hm c label t stored b read phaseOne
  let basis := CompactBasisWeights.encode C (fun i : Fin (rowCount G) => b[i]) z.point z.affine z.nonnegative
  have fixed : (fun i : Fin (rowCount G) => b[i]) = CompactTightRead.rhs G c := funext read
  exact (CompactBasisRead.certified C same (fixed ▸ basis.val.value)).value

/-- Build the physical certificate using the rounded phase-I routine on the
actual sparse coefficient table of the submitted minimizing label. -/
def atLabel (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (label : {f : Pinned G // f ∈ minimizers G c}) : {a : Answer G // a.check c = true} :=
  let t := (SparseCoefficients.compactMeasured hn label.val).value
  atStoredLabelWith hn hm c label t rfl (RepairComparisonGrid.repairAuxiliary t.cells)

/-- The point passed to basis reduction on the capacities supplied to the
certificate routine. The rounded price computation determines its table. -/
def repairedPoint (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Fin (colCount G) → ℚ :=
  let label := (RoundedGridReply.original hn hm c).1
  let t := (SparseCoefficients.compactMeasured hn label.val).value
  let b := Vector.ofFn (CompactTightRead.rhs G c)
  (storedRepair hn hm c label t rfl b (fun i => Vector.getElem_ofFn i.isLt)
    (RepairComparisonGrid.repairAuxiliary t.cells)).point

/-- The gateway to sign repair consumes precisely the label computed by the
rounded price search on the input capacities. -/
def certificate (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : {a : Answer G // a.check c = true} :=
  atLabel hn hm c (RoundedGridReply.original hn hm c).1

/-- The original pricing answer supplies the label and fixes its sparse
table. The rounded auxiliary solver on precisely that table supplies the
sign-repaired vector which the physical certificate encodes. -/
theorem certificate_from_rounded_solvers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let label := (RoundedGridReply.original hn hm c).1
    let t := (SparseCoefficients.compactMeasured hn label.val).value
    certificate hn hm c =
      atStoredLabelWith hn hm c label t rfl (RoundedRepairPhase.repairAuxiliary t.cells) := by
  dsimp only [certificate,atLabel]
  rw [RepairComparisonGrid.repairAuxiliary_eq]

/-- Finish the half-grid construction from a given checked rational solution.
The successful grid test returns immediately. Its other branch solves and
writes the original-edge generators using the same supplied certificate. -/
def finish (solve : UnitMethod n m) (G : Network n m) (c : Fin G.nE → ℕ)
    (eu : InnerEuler G c) (cert : {a : Answer G // a.check c = true}) :
    GridReweight.Output G c 2 :=
  let check := GridReweight.attempt (by decide : 0<2) c cert.val cert.property
  match check.value with
  | some answer => answer
  | none =>
    let a := initial G cert.val
    let valid := check_initial G c _ cert.property
    let P := prepareCone c eu a valid
    (assembleWith (S := P.setup.value) solve P.generators (admissible a valid)).answer

def eulerWith (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (G : Network n m)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) : GridReweight.Output G c 2 :=
  finish solve G c eu (certificate hn hm c)

def generalWith (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (G : Network n m)
    (c : Fin G.nE → ℕ) : GridReweight.Output G c 4 :=
  let d := StrongSparseSpectrum.doubledTable (G := G) c
  let eqn : d = doubleCapacity (G := G) c := StrongSparseSpectrum.doubledTable_eq c
  let a := eulerWith hn hm solve G d (eqn.symm ▸ innerEuler_doubleCapacity c)
  ⟨a.val, from_doubled 2 (by decide) c a.val (eqn ▸ a.property.1)⟩

def euler (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large) (G : Network n m)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) : GridReweight.Output G c 2 :=
  eulerWith hn hm (PositiveArity.unit hn hm backend) G c eu

def general (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large) (G : Network n m)
    (c : Fin G.nE → ℕ) : GridReweight.Output G c 4 :=
  generalWith hn hm (PositiveArity.unit hn hm backend) G c

/-- Both parts of the certificate concern the actual returned original rows. -/
theorem euler_spec (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large) (G : Network n m)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) :
    let ps := interpret 2 (euler hn hm backend G c eu).val
    Optimal G c ps ∧ OnGrid 2 ps := (euler hn hm backend G c eu).property

theorem general_spec (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    let ps := interpret 4 (general hn hm backend G c).val
    Optimal G c ps ∧ OnGrid 4 ps := (general hn hm backend G c).property

/-- The original capacities for the first price search are doubled only in
the general case. The rows written for that very search are returned on
the original quarter grid, with no second price search in the rescaling. -/
theorem general_rows_from_rounded_price (hn : 0<n) (hm : 0<m)
    (backend : PositiveArity.Large) (G : Network n m) (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G := G) c
    let eu : InnerEuler G d := by dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
    let label := (RoundedGridReply.original hn hm d).1
    (general hn hm backend G c).val =
      (finish (PositiveArity.unit hn hm backend) G d eu (atLabel hn hm d label)).val := rfl

open CapacityRays RawPriceProgress RawPriceLoop
open private run ask step from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop

private theorem ask_label {H : ℕ} (oracle : Oracle G H) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE H) :
    (ask oracle b legal).label = (oracle b legal).label := by
  have transport {x y : Fin G.nE → ℕ} (eqn : x = y) (hy : ∀ e, y e ≤ limit G.nE H) :
      (eqn ▸ oracle x (eqn ▸ hy) : Reply G y H).label = (oracle y hy).label := by cases eqn; rfl
  have eqn : (fun i : Fin G.nE => (Vector.ofFn b)[i]) = b :=
    funext fun i => Vector.getElem_ofFn i.isLt
  exact transport eqn legal

/-- In particular, zero physical capacities do not avoid the bounded oracle:
the first rounded reply is exactly the one whose label the original price
search returns and passes to the compact solve. -/
theorem first_zero_price (hn : 0<n) (hm : 0<m) (G : Network n m) :
    let c := fun _ : Fin G.nE => 0
    let price := RoundedGridReply.original hn hm c
    price.2.1 = 1 ∧ price.1.val = (RoundedGridReply.reply hn hm c).label := by
  let c := fun _ : Fin G.nE => 0
  let H := PhysicalPricing.allowance G
  let oracle : Oracle G H := fun b _ => RoundedGridReply.reply hn hm b
  let project := RawPriceProjection.directionWithWork (G := G) c
  have hd := ZeroPricingQuery.zero_direction G (project []).1
  have agg : aggregate (G := G) [] = c := by funext e; simp [aggregate,c]
  have aux (fuel : ℕ) (kept : Kept c []) (len : ([] : List (Ray G)).length+fuel ≤ G.nE)
      (budget : G.nE ≤ Module.finrank ℚ (space ([] : List (Ray G))) + fuel) :
      let z := run c H project oracle fuel [] kept len budget
      z.2.1 = 1 ∧ z.1.val = (RoundedGridReply.reply hn hm c).label := by
    cases fuel <;> rw [run] <;> simp only [hd,step]
    all_goals
      refine ⟨True.intro,?_⟩
      rw [ask_label]
      change (RoundedGridReply.reply hn hm (aggregate (G := G) [])).label = _
      rw [agg]

  exact aux G.nE _ _ _

/-- Actual pairs of multiplicands when the opening grid test misses.
Construction uses the very same checked rational certificate as `finish`. -/
def writerAfterMiss (solve : UnitMethod n m) (G : Network n m) (d : Fin G.nE → ℕ)
    (eu : InnerEuler G d) (cert : {a : Answer G // a.check d = true}) :=
  let a := initial G cert.val
  let valid := check_initial G d _ cert.property
  let P := prepareCone d eu a valid
  FinalOutputBits.writerInputs (S := P.setup.value) solve P.generators (admissible a valid)

private theorem finish_writer_bits (solve : UnitMethod n m) (G : Network n m) (d c : Fin G.nE → ℕ)
    (eu : InnerEuler G d) (cap : ∀ e, d e ≤ 2*c e) (cert : {a : Answer G // a.check d = true})
    (h : (GridReweight.attempt (by decide : 0<2) d cert.val cert.property).value = none) :
    let xs := writerAfterMiss solve G d eu cert
    (finish solve G d eu cert).val =
      RawPaths.positiveCounts (xs.map fun v => (v.2.1,v.1*v.2.2)) ∧
    FinalOutputBits.ProductsFit G c xs := by
  let a := initial G cert.val
  let valid := check_initial G d _ cert.property
  let P := prepareCone d eu a valid
  let adm := admissible a valid
  change (finish solve G d eu cert).val = _ ∧ _
  refine ⟨?_,?_⟩
  · simp only [finish,h]
    exact FinalOutputBits.assembled_eq (S := P.setup.value) solve P.generators adm
  · intro v mem
    obtain ⟨⟨e,co⟩,f,_,small,prod⟩ := FinalOutputBits.writer_input_bounds
      (S := P.setup.value) solve P.generators adm cap (v:=v) mem
    have fits {x : ℕ} (e : Fin G.nE) (bd : x ≤ 4*c e) : x.size ≤ PathBitSize.capacityBits c + 2 :=
      (size_of_grid_count (by decide : 4 ≤ 4) bd).trans (Nat.add_le_add_right (edge_bits c e) 2)
    exact ⟨fits e (by omega), fits f (small.trans prod), fits f prod⟩

theorem general_writer_bits (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large)
    (G : Network n m) (c : Fin G.nE → ℕ) :
    let solve := PositiveArity.unit hn hm backend
    let d := StrongSparseSpectrum.doubledTable (G := G) c
    let cert := certificate hn hm d
    let eu : InnerEuler G d := by dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
    let xs := writerAfterMiss solve G d eu cert
    (GridReweight.attempt (by decide : 0<2) d cert.val cert.property).value = none →
    (general hn hm backend G c).val = RawPaths.positiveCounts (xs.map fun v => (v.2.1,v.1*v.2.2)) ∧
      FinalOutputBits.ProductsFit G c xs := by
  dsimp only
  intro h
  apply finish_writer_bits _ _ _ c _ _ _ h
  intro e
  rw [StrongSparseSpectrum.doubledTable_eq]
  rfl

end Multiflow.DoubleClique.RoundedOriginalSolver
