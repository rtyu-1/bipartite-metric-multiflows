import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedParityWork
import Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameBudget

/-! Compute the physical chart once and use it to encode the completed ray
basis once per column. This ledger combines chart setup, the column reads,
each signed coordinate division, and the determinant/adjugate frame work. -/
namespace Multiflow.DoubleClique.CapacityRays
open Matrix Algorithm.ArithmeticCone AlgorithmArithmeticCG GeneratorAssembly
open private basisMatrix basis_nonsingular from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart
open private rayHeight from Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameBudget
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem rayScan (r : Ray G) : (match r with | .path p => p.steps.length | .slack _ => 1) ≤ G.nE+1 := by
  cases r with
  | slack _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | path p =>
    have nd := edges_nodup _ p.walksTo p.simple
    have fit := Finset.card_le_univ (p.steps.map Prod.fst).toFinset
    rw [List.toFinset_card_of_nodup nd,List.length_map,Fintype.card_fin] at fit
    exact fit.trans (Nat.le_succ _)

private def rayFee (r : Ray G) : ℕ :=
  match r with | .path p => p.steps.length | .slack _ => 1

/-- Starting with a completed physical basis, materialize the chart and
scaled-inverse frame consumed by the lattice descent. -/
def measuredStart (B : FullBasis G c l) (euler : InnerEuler G c) : Work (Start G c l G.nE) := by
  let tab := CachedParity.prepare (CachedParity.rows G)
  let Q := CachedParity.chartOf G tab rfl
  let cols := Vector.ofFn (fun j => tab.value.encode (fun e => ((B.ray j).column e:ℤ)))
  let A : Mat G.nE := fun i j => cols[j].value[i]
  have matchA : A=basisMatrix Q B := by
    ext i j
    simp only [basisMatrix,A,cols,Fin.getElem_fin,Vector.getElem_ofFn]
    rfl
  let f := Frame.fastWork A (matchA ▸ basis_nonsingular Q B)
  let total := tab.ops+G.nV*(n+m)+(∑ j : Fin G.nE, (G.nE*rayFee (B.ray j)+cols[j].ops))+f.ops
  exact ⟨startFromBasis Q B f.value matchA euler,total⟩

/-- The tabulated initialization has the determinant of the encoded physical
basis, as required by graph-only descent-round bounds. -/
theorem measuredStart_modulus (B : FullBasis G c l) (euler : InnerEuler G c) :
    (measuredStart B euler).value.f.d = (basisFrame (parityChart G) B).value.d := by
  rw [←Frame.modulus_abs,←Frame.modulus_abs]
  congr 2
  ext i j
  change ((Vector.ofFn (fun j => (CachedParity.prepare (CachedParity.rows G)).value.encode
    (fun e => ((B.ray j).column e:ℤ))))[j].value[i]) = basisMatrix (parityChart G) B i j
  simp only [basisMatrix,Fin.getElem_fin,Vector.getElem_ofFn]
  exact (CachedParity.equivalent _).2 _ i

theorem measuredStart_work (B : FullBasis G c l) (euler : InnerEuler G c) :
    let s := 1+G.nV+G.nE
    (measuredStart B euler).ops ≤ 180*s^4*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have e : G.nE+1≤s := by dsimp [s];omega
  have sp : 0<s := by dsimp [s];omega
  have lp : 0<L := by dsimp [L];omega
  let tab := CachedParity.prepare (CachedParity.rows G)
  let Q := CachedParity.chartOf G tab rfl
  let cols := Vector.ofFn (fun j => tab.value.encode (fun e => ((B.ray j).column e:ℤ)))
  let A : Mat G.nE := fun i j => cols[j].value[i]
  have same : A=basisMatrix (parityChart G) B := by
    ext i j
    simp only [basisMatrix,A,cols,Fin.getElem_fin,Vector.getElem_ofFn]
    exact (CachedParity.equivalent _).2 _ i
  have setup : tab.ops+G.nV*(n+m) ≤ 64*s^3 := CachedParity.chart_setup_work G
  have each (j : Fin G.nE) : G.nE*rayFee (B.ray j)+cols[j].ops ≤ s*s+40*s^2*L := by
    apply Nat.add_le_add (Nat.mul_le_mul (by omega) ((rayScan _).trans e))
    simpa only [cols,Fin.getElem_fin,Vector.getElem_ofFn] using
      CachedParity.encode_numbers_work G _ (rayHeight (B.ray j))
  have sums : (∑ j, (G.nE*rayFee (B.ray j)+cols[j].ops)) ≤ s*(s*s+40*s^2*L) := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)).trans
    simpa using Nat.mul_le_mul_right (s*s+40*s^2*L) (show G.nE≤s by omega)
  have goal (nz : A.det≠0) : (Frame.fastWork A nz).ops ≤ 72*s^4*L := by
    have raw := basisFrame_work B
    simpa only [same,basisFrame] using raw
  change tab.ops+G.nV*(n+m)+(∑ j,(G.nE*rayFee (B.ray j)+cols[j].ops))+(Frame.fastWork A _).ops ≤ _
  apply (Nat.add_le_add (Nat.add_le_add setup sums) (goal _)).trans
  have grow : s^3 ≤ s^4 := Nat.pow_le_pow_right sp (by decide)
  have lg : s^4 ≤ s^4*L := Nat.le_mul_of_pos_right _ lp
  have both : s^3*L ≤ s^4*L := Nat.mul_le_mul_right _ grow
  change 64*s^3+s*(s*s+40*s^2*L)+72*s^4*L ≤ 180*s^4*L
  nlinarith only [grow,lg,both]

end Multiflow.DoubleClique.CapacityRays
