import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeWork

/-! Charge the positive generators used by the arbitrary-capacity solver:
the common descent and every materialized original-edge column. -/
namespace Multiflow.DoubleClique.SparseCapacityReduction

open GeneratorAssembly CapacityRays CapacityReduction
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
variable {n m : ℕ} {G : Network n m}

private theorem read_work {p : ℕ} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    (S : Start G c l p) (r : ConeRun S) {s : ℕ} (size : G.nE+1≤s) :
    r.readOps≤4*s^4 := by
  have pos : 0<s := by omega
  exact (r.read_bound S).trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left size 3).trans (Nat.pow_le_pow_right pos (by decide : 3≤4))))

/-- A checked numerical answer determines this list. Its bound uses only
the number of original vertices and edges. -/
theorem prepared_refinement_work (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (a : Fractional G) (checked : a.check c=true) :
    let N := 2+G.nV+G.nE
    let L := 1+Nat.clog 2 N
    let P := prepareCone c even a checked
    P.generators.descentOps+P.generators.readOps ≤ 41000004*N^4*L^4 := by
  let N := 2+G.nV+G.nE
  let L := 1+Nat.clog 2 N
  let P := prepareCone c even a checked
  have size : G.nE+1≤N := by dsimp [N];omega
  have fast : P.generators.descentOps ≤ 41000000*N^4*L^4 :=
    P.generators.descent_eq.trans_le (frameReport_cone_work c even a checked)
  have read := read_work P.setup.value P.generators size
  have lp : 0<L := by dsimp [L];omega
  have bill := Nat.add_le_add fast (read.trans (Nat.le_mul_of_pos_right _ (pow_pos lp 4)))
  calc
    _ ≤ 41000000*N^4*L^4+4*N^4*L^4 := bill
    _ = _ := by ring

/-- The original strong primal/dual call, parsing, initialization, entire
refinement and positive-generator extraction run on the same physical frame. -/
theorem initial_positive_cone_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let s := 3+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let lp := StrongBackendDispatch.certified G c
    let P := prepareCone c even (initial G lp.value.val) (check_initial G c _ lp.value.property)
    lp.ops+P.ops ≤ 161000000000041001213*s^4*(s.sqrt+1)*L^6+16 := by
  let s := 3+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let lp := StrongBackendDispatch.certified G c
  let P := prepareCone c even (initial G lp.value.val) (check_initial G c _ lp.value.property)
  have core : lp.ops+P.setup.ops+P.generators.descentOps ≤
      161000000000041001209*s^4*(s.sqrt+1)*L^6+16 := by
    rw [P.generators.descent_eq]
    exact initial_cone_work hn hm c even
  have size : G.nE+1≤s := by dsimp [s];omega
  have read := read_work P.setup.value P.generators size
  have lp' : 0<L := by dsimp [L];omega
  have big := (Nat.le_mul_of_pos_right (4*s^4) (Nat.succ_pos s.sqrt)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos lp' 6))
  calc
    lp.ops+P.ops = lp.ops+P.setup.ops+P.generators.descentOps+P.generators.readOps := by
      simp only [PreparedCone.ops,Nat.add_assoc]
    _ ≤ (161000000000041001209*s^4*(s.sqrt+1)*L^6+16)+4*s^4*(s.sqrt+1)*L^6 :=
      Nat.add_le_add core (read.trans big)
    _ = _ := by ring

end Multiflow.DoubleClique.SparseCapacityReduction
