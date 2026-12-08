import Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongOutputSize

/-! Original physical optimum and parsing and initialization of its
capacity frame, counted together before cone refinement. -/
namespace Multiflow.DoubleClique.SparseCapacityReduction
open GeneratorAssembly CapacityReduction
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
variable {n m : ℕ} (G : Network n m) (hn : 0<n) (hm : 0<m)

private theorem append_setup (c : Fin G.nE→ℕ) (ops q : ℕ)
    (cost : ops ≤ q*(1+G.nV+G.nE)^4*(1+Nat.clog 2 (1+G.nV+G.nE))) :
    let s := 3+G.nV+G.nE
    (StrongBackendDispatch.certified G c).ops+ops ≤
      (161000000000000000000+q)*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^6+16 := by
  let s := 3+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have h : 1+G.nV+G.nE ≤ s := by dsimp [s];omega
  have hL : 1+Nat.clog 2 (1+G.nV+G.nE) ≤ L := Nat.add_le_add_left (Nat.clog_mono_right 2 h) 1
  have Lp : 0<L := by dsimp [L];omega
  have L6 : L ≤ L^6 := by simpa using Nat.pow_le_pow_right Lp (by decide : 1≤6)
  have power := Nat.mul_le_mul (Nat.pow_le_pow_left h 4) hL
  have poly : s^4*L ≤ s^4*(s.sqrt+1)*L^6 :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)) L6
  have small := Nat.mul_le_mul_left q (power.trans poly)
  rw [Nat.mul_assoc] at cost
  exact (Nat.add_le_add (StrongBackendDispatch.solve_work G c) (cost.trans small)).trans_eq (by
    change 161000000000000000000*s^4*(s.sqrt+1)*L^6+16+q*(s^4*(s.sqrt+1)*L^6) =
      (161000000000000000000+q)*s^4*(s.sqrt+1)*L^6+16
    ring)

include hn hm in
theorem initial_frame_work (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let s := 3+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let result := StrongBackendDispatch.certified G c
    let a := initial G result.value.val
    let frame := frameSetup c even a (check_initial G c _ result.value.property)
    result.ops+frame.ops ≤ 161000000000000001100*s^4*(s.sqrt+1)*L^6+16 := by
  let result := StrongBackendDispatch.certified G c
  let a := initial G result.value.val
  have size : a.paths.length ≤ LaneClass.count n m*G.nE := StrongBackendDispatch.positive_length hn hm c
  exact append_setup G c _ 1100 (frameSetup_sparse c even a (check_initial G c _ result.value.property) size)

include hn hm in
/-- Original rational optimum, physical record parsing, and all frame
initialization arithmetic for the frame used by the sparse solver. -/
theorem initial_parsed_frame_work (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let s := 3+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let result := StrongBackendDispatch.certified G c
    let a := initial G result.value.val
    let frame := frameReport c even a (check_initial G c _ result.value.property)
    result.ops+frame.ops ≤ 161000000000000001209*s^4*(s.sqrt+1)*L^6+16 := by
  let result := StrongBackendDispatch.certified G c
  let a := initial G result.value.val
  have size : a.paths.length ≤ LaneClass.count n m*G.nE := StrongBackendDispatch.positive_length hn hm c
  exact append_setup G c _ 1209 (frameReport_sparse c even a (check_initial G c _ result.value.property) size)

end Multiflow.DoubleClique.SparseCapacityReduction
