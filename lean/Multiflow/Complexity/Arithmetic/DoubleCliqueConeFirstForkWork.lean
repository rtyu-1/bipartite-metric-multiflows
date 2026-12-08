import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseGeneratorDimension
import Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork

/-! Scalar work of the first consecutive fork phase on all positive
columns of the measured cone descent. Integral tails bypass the phase. -/
namespace Multiflow.DoubleClique.ConeFirstForkWork
open CapacityRays GeneratorChannels GeneratorAssembly Island.ForkPhaseWork
open Multiflow.AlgorithmArithmeticSparse (Work)
open private log_monomial from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
variable {n m p : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

/-- Use the same zero-tail test and the same actual four-valent child as
the generator solver. A positive coefficient is never expanded into
separate copies of its physical generator. -/
def piece (hn : 0<n) (hm : 0<m) (g : GeneratorCore.Piece G l) :
    Work (Option (Island.PersistentForkLoop.Output n m)) :=
  if RawPaths.rewardUnits (ReserveCore.tails g.den g.paths)=0 then ⟨none,0⟩ else
    let rows := unitRows g
    let phase := boundedPhase hn hm (FourGraph G g rows) (FourCap G g rows)
    ⟨some phase.value,phase.ops⟩

private def bill (s : ℕ) := 3840000000*s^3*(s.sqrt+1)*(1+Nat.clog 2 s)^4

private theorem bill_mono {x y : ℕ} (xy : x≤y) : bill x≤bill y :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xy 3))
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt xy) 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 xy) 1) 4)

theorem piece_work (hn : 0<n) (hm : 0<m) (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    (piece hn hm g).ops ≤ bill (2*childDimension G) := by
  unfold piece
  split
  · exact Nat.zero_le _
  · let rows := unitRows g
    let H := FourGraph G g rows
    let a := FourCap G g rows
    have unit : ∀ i,a i≤1 := (piece_four_spec g adm).1.1
    have dims := piece_child_dimension g adm
    change 2+H.nV+H.nE ≤ childDimension G at dims
    exact (boundedPhase_physical hn hm H a unit).trans (bill_mono (by omega))

private def collect (hn : 0<n) (hm : 0<m) {S : Start G c l p} :
    List (WeightedPiece S) → Work (List (Option (Island.PersistentForkLoop.Output n m)))
  | [] => ⟨[],0⟩
  | q::qs =>
    let one := piece hn hm q.piece
    let tail := collect hn hm qs
    ⟨one.value::tail.value,one.ops+tail.ops⟩

private theorem collect_work (hn : 0<n) (hm : 0<m) {S : Start G c l p}
    (qs : List (WeightedPiece S)) (adm : Admissible G l) :
    (collect hn hm qs).ops ≤ qs.length*bill (2*childDimension G) := by
  induction qs with
  | nil => simp [collect]
  | cons q qs ih =>
    simp only [collect,List.length_cons]
    rw [Nat.succ_mul qs.length]
    exact (Nat.add_le_add (piece_work hn hm q.piece adm) ih).trans_eq (Nat.add_comm ..)

/-- Consume an already cached cone descent. The returned list aligns
with its positive columns; a closed integral tail has result none. -/
def onRun (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S) :=
  collect hn hm r.pieces

/-- Entry point from the starting frame, with one descent and one physical
fork phase per positive generator with a nonzero tail. The counter covers
the scalar queries of these phases. -/
def run (hn : 0<n) (hm : 0<m) (S : Start G c l p) := onRun hn hm (coneRun S)

theorem dimension_work (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S)
    (adm : Admissible G l) :
    let D := 2*childDimension G
    (onRun hn hm r).ops ≤ G.nE*(3840000000*D^3*(D.sqrt+1)*(1+Nat.clog 2 D)^4) :=
  (collect_work hn hm r.pieces adm).trans (Nat.mul_le_mul_right _ (r.size S))

private theorem dims (G : Network n m) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    let D := 2*childDimension G
    D ≤ 6664*N*L^2 ∧ D.sqrt+1 ≤ 82*(N.sqrt+1)*L ∧ 1+Nat.clog 2 D ≤ 17*L := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let D := 2*childDimension G
  have lp : 0<L := by dsimp [L];omega
  have ll : N.log2+1≤L := by
    rw [Nat.log2_eq_log_two]
    dsimp [L];have h := Nat.log_le_clog 2 N;omega
  have bound : D≤6664*N*L^2 := by
    change 2*(3332*N*(N.log2+1)^2)≤_
    have m := Nat.mul_le_mul_left (2*(3332*N)) (Nat.pow_le_pow_left ll 2)
    simpa only [←Nat.mul_assoc] using m
  have root : D.sqrt+1≤82*(N.sqrt+1)*L := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    have lt' := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' N) (by decide : 0<6724)) (Nat.pow_pos lp (n:=2))
    have m := Nat.mul_le_mul_right (N*L^2) (by decide : 6664≤6724)
    calc D ≤ 6664*N*L^2 := bound
         _ ≤ 6724*N*L^2 := by simpa only [Nat.mul_assoc] using m
         _ < 6724*(N.sqrt+1)^2*L^2 := lt'
         _ = _ := by ring
  have lg := log_monomial D N L 13 1 2 (bound.trans (by
    norm_num; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  have llog := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (Nat.lt_two_pow_self : L<2^L).le
  dsimp only [L] at lg llog lp
  exact ⟨bound,root,by change 1+Nat.clog 2 D ≤ 17*(1+Nat.clog 2 N); omega⟩

/-- An explicit graph-only nine-halves bound for the scalar evaluations
of the first fork phases, before continuing the unit recursion. -/
theorem physical_work (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S)
    (adm : Admissible G l) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (onRun hn hm r).ops ≤ 7782976649157110661120000000*N^4*(N.sqrt+1)*L^11 := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let D := 2*childDimension G
  have edges : G.nE≤N := by dsimp [N,inputSize];omega
  obtain ⟨sz,rt,lg⟩ := dims G
  have per := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3840000000 (Nat.pow_le_pow_left sz 3))
    rt) (Nat.pow_le_pow_left lg 4)
  apply (dimension_work hn hm r adm).trans
  exact (Nat.mul_le_mul edges per).trans_eq (by ring)

theorem run_work (hn : 0<n) (hm : 0<m) (S : Start G c l p) (adm : Admissible G l) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (run hn hm S).ops ≤ 7782976649157110661120000000*N^4*(N.sqrt+1)*L^11 :=
  physical_work hn hm (coneRun S) adm

end Multiflow.DoubleClique.ConeFirstForkWork
