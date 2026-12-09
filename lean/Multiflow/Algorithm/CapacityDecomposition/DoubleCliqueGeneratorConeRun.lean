import Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction
import Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeSize

/-! Cache the measured descent once and materialize only its positive
physical generators. The determinant estimate uses the original doubled
slack and path-incidence columns, before changing parity coordinates. -/
namespace Multiflow.DoubleClique.CapacityRays

open Algorithm.ArithmeticCone GeneratorAssembly GeneratorCore Matrix
open private basisMatrix basis_nonsingular physical_basis from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart
open private det_bits from Multiflow.Complexity.Arithmetic.AlgorithmArithmeticConeSize

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem physical_height (r : Ray G) (e : Fin G.nE) : |(r.column e : ℤ)| ≤ 2 := by
  cases r with
  | path p => by_cases used : p.uses e <;> simp [Ray.column,used]
  | slack j => by_cases eq : j=e <;> simp [Ray.column,eq]

/-- A parity-coordinate basis has determinant dividing the physical one. -/
theorem chart_modulus (Q : ParityChart G) (B : FullBasis G c l) :
    (basisFrame Q B).value.d ≤
      2^(G.nE*(1+Nat.clog 2 G.nE)) := by
  let A := basisMatrix Q B
  have hp : G.nE ≤ 2^(Nat.clog 2 G.nE) := Nat.le_pow_clog (by decide) _
  have height : Height (Q.E*A) ((2:ℤ)^1) := by
    intro e j
    simpa [A,physical_basis] using physical_height (B.ray j) e
  have bound := det_bits (Q.E*A) hp height
  rw [Matrix.det_mul,abs_mul,← Int.natCast_natAbs,← Int.natCast_natAbs] at bound
  have nat : Q.E.det.natAbs * A.det.natAbs ≤ 2^(G.nE*(1+Nat.clog 2 G.nE)) := by exact_mod_cast bound
  have one : 1 ≤ Q.E.det.natAbs := Int.natAbs_pos.mpr Q.nonsingular
  rw [basisFrame,Frame.fastWork_d]
  exact (Nat.le_mul_of_pos_left _ one).trans nat

theorem buildStart_rounds (Q : ParityChart G) (euler : InnerEuler G c) (den : ℕ) (ps : Counts G)
    (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) :
    let S := buildStart Q c euler den ps l valid adm opt
    S.run.pivots ≤ 4*G.nE*(G.nE*(1+Nat.clog 2 G.nE)) := by
  let B := complete (compress c den ps l valid adm opt)
  let S := buildStart Q c euler den ps l valid adm opt
  have bound : S.f.d ≤ 2^(G.nE*(1+Nat.clog 2 G.nE)) := chart_modulus Q B
  exact (S.run.rounds _ _).trans (Nat.mul_le_mul_left _ ((Nat.le_pow_iff_clog_le (by decide)).1 bound))

variable {p : ℕ}

/-- A retained column optionally solves a nonintegral tail. Its coefficient
is carried as an integer and never expanded into separate copies. -/
structure WeightedPiece (S : Start G c l p) where
  index : Fin p
  positive : 0 < S.run.b index
  copies : ℕ
  copies_eq : copies = FrameSolver.copies S index
  piece : Piece G l
  piece_eq : piece = FrameSolver.piece S index positive

structure ConeRun (S : Start G c l p) where
  pieces : List (WeightedPiece S)
  indices : pieces.map WeightedPiece.index = (List.finRange p).filter (fun i => decide (0 < S.run.b i))
  pivots : ℕ
  pivots_eq : pivots = S.run.pivots
  descentOps : ℕ
  descent_eq : descentOps = S.run.work
  readOps : ℕ
  read_eq : readOps = p + pieces.length*(1+2*G.nE*p)

private theorem piece_ext (g h : Piece G l) (cap : g.capacity=h.capacity) (rays : g.rays=h.rays) : g=h := by
  cases g; cases h; simp_all

private def weightedPiece (S : Start G c l p) (out : ShortCone.Result S.f (current S.f.A S.b))
    (eq : out = S.run) (i : Fin p) : Option (WeightedPiece S) :=
  if h : 0 < out.b i then
    let cap := Vector.ofFn fun e => ((S.E*out.frame.A) e i).toNat
    let rows := List.ofFn fun j => (S.ray j,out.rayCoords i j)
    have positive : 0 < S.run.b i := eq ▸ h
    let ref := FrameSolver.piece S i positive
    have cEq : (fun e : Fin G.nE => cap[e])=ref.capacity := by
      funext e; simp [cap,eq,ref,FrameSolver.piece,Start.capacity]
    have rEq : rows=ref.rays := by simp [rows,ref,FrameSolver.piece,Start.rows,eq]
    let g : Piece G l := {
      capacity := fun e => cap[e]
      rays := rows
      euler := cEq ▸ ref.euler
      sparse := rEq ▸ ref.sparse
      nonnegative := rEq ▸ ref.nonnegative
      represented_eq := by
        intro e
        rw [rEq,show cap[e] = ref.capacity e from congrFun cEq e]
        exact ref.represented_eq e
      tight := rEq ▸ ref.tight }
    have exactPiece : g=ref := piece_ext g ref cEq rEq
    some ⟨i,positive,(out.b i).num.toNat,by simp only [eq,FrameSolver.copies],g,exactPiece⟩
  else none

/-- The closure traversing columns captures one `out`. Each retained
capacity coordinate is tabulated once from one physical matrix product. -/
def coneRun (S : Start G c l p) : ConeRun S := by
  let out := S.run
  let pieces := (List.finRange p).filterMap (weightedPiece S out rfl)
  have indices : pieces.map WeightedPiece.index = (List.finRange p).filter (fun i => decide (0 < S.run.b i)) := by
    change ((List.finRange p).filterMap (weightedPiece S out rfl)).map WeightedPiece.index = _
    rw [List.map_filterMap,← List.filterMap_eq_filter]
    apply congrArg (fun f => (List.finRange p).filterMap f)
    funext i
    unfold weightedPiece
    by_cases positive : 0<out.b i
    · rw [dif_pos positive]; change some i = _
      exact (show some i = Option.guard (fun j => decide (0<out.b j)) i by simp [Option.guard,positive])
    · rw [dif_neg positive]; change none = _
      exact (show none = Option.guard (fun j => decide (0<out.b j)) i by simp [Option.guard,positive])

  exact ⟨pieces,indices,out.pivots,rfl,out.work,rfl,p+pieces.length*(1+2*G.nE*p),rfl⟩

theorem ConeRun.size (S : Start G c l p) (r : ConeRun S) : r.pieces.length ≤ G.nE := by
  have h := congrArg List.length r.indices
  rw [List.length_map] at h
  rw [h]
  exact (List.length_filter_le ..).trans (List.length_finRange.le.trans S.width)

theorem ConeRun.read_bound (S : Start G c l p) (r : ConeRun S) : r.readOps ≤ 4*(G.nE+1)^3 := by
  rw [r.read_eq]
  calc
    _ ≤ G.nE + G.nE*(1+2*G.nE*G.nE) := by gcongr <;> first | exact S.width | exact r.size S
    _ ≤ _ := by nlinarith only [Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3)]

end Multiflow.DoubleClique.CapacityRays
