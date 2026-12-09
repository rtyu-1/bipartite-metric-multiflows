import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeBudget
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun
import Multiflow.Optimization.Pricing.DoubleCliqueSparseInitialWork

/-! All pivots of the sparse capacity cone, starting from the parsed exact
physical optimum on the original graph. The starting determinant bound
comes from the measured frame, including the actual parity chart. -/
namespace Multiflow.DoubleClique
open GeneratorAssembly Algorithm.ArithmeticCone
variable {n m : ℕ} {G : Network n m}

namespace CapacityRays

theorem initialize_short_work (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (den : ℕ) (ps : Counts G)
    (l : Fin G.nE → ℝ) (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps)=dualCost G c l) :
    let N := 2+G.nV+G.nE
    let S := (buildMeasured c euler den ps l valid adm opt).value
    (ShortCone.run S.f S.b S.nn).work ≤ 41000000*N^4*(1+Nat.clog 2 N)^4 := by
  let B := (measuredBasis c den ps l valid adm opt).value
  let S := (measuredStart B euler).value
  have det : S.f.d ≤ 2^(G.nE*(1+Nat.clog 2 G.nE)) :=
    (measuredStart_modulus B euler).trans_le (chart_modulus (parityChart G) B)
  exact (ShortCone.run S.f S.b S.nn).original_work S.f _ (2+G.nV+G.nE) (by omega) (by omega) det

end CapacityRays

namespace CapacityReduction
open private finishStart from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction

private theorem finish_cone_work (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (a : Fractional G)
    (checked : a.check c=true) (rows : Option (Counts G)) (eq : rows=RawPaths.parse G a.paths) :
    let N := 2+G.nV+G.nE
    let S := (finishStart c euler a checked rows eq).value
    (ShortCone.run S.f S.b S.nn).work ≤ 41000000*N^4*(1+Nat.clog 2 N)^4 := by
  cases rows with
  | none =>
    obtain ⟨ps,yes,_⟩ := OutputCheck.check_primal_dual G c _ _ _ _ checked
    rw [←eq] at yes;contradiction
  | some ps => apply CapacityRays.initialize_short_work

theorem frameReport_cone_work (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (a : Fractional G)
    (checked : a.check c=true) :
    let N := 2+G.nV+G.nE
    let S := (frameReport c euler a checked).value
    (ShortCone.run S.f S.b S.nn).work ≤ 41000000*N^4*(1+Nat.clog 2 N)^4 :=
  finish_cone_work c euler a checked _ (RawParseWork.parse_spec G a.paths).1

/-- The whole cone charge after the initial rational solve: decoding the
physical certificate, constructing its frame, and every subsequent pivot. -/
theorem frame_and_cone_work (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (a : Fractional G)
    (checked : a.check c=true) (size : a.paths.length≤LaneClass.count n m*G.nE) :
    let N := 2+G.nV+G.nE
    let report := frameReport c euler a checked
    let S := report.value
    report.ops+(ShortCone.run S.f S.b S.nn).work≤41001209*N^4*(1+Nat.clog 2 N)^4 := by
  let N := 2+G.nV+G.nE
  let L := 1+Nat.clog 2 N
  let s := 1+G.nV+G.nE
  have sn : s≤N := by dsimp [s,N];omega
  have ll : 1+Nat.clog 2 s≤L := Nat.add_le_add_left (Nat.clog_mono_right 2 sn) 1
  have pos : 0<L := by dsimp [L];omega
  have power : L≤L^4 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤4)
  have fine := frameReport_sparse c euler a checked size
  have init := fine.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1209 (Nat.pow_le_pow_left sn 4)) (ll.trans power))
  apply (Nat.add_le_add init (frameReport_cone_work c euler a checked)).trans_eq
  change 1209*N^4*L^4+41000000*N^4*L^4=41001209*N^4*L^4
  ring

end CapacityReduction

namespace SparseCapacityReduction
open CapacityReduction
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral

/-- Original non-oracular instance of the quartic cone charge. -/
theorem cone_phase_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let N := 2+G.nV+G.nE
    let lp := StrongBackendDispatch.certified G c
    let a := initial G lp.value.val
    let report := frameReport c even a (check_initial G c _ lp.value.property)
    let S := report.value
    report.ops+(ShortCone.run S.f S.b S.nn).work≤41001209*N^4*(1+Nat.clog 2 N)^4 :=
  frame_and_cone_work c even _ _ (StrongBackendDispatch.positive_length hn hm c)

/-- Includes the strong primal/dual solve, path parsing, frame initialization,
and the complete short-pool refinement on precisely that initialized frame. -/
theorem initial_cone_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    let s := 3+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let lp := StrongBackendDispatch.certified G c
    let a := initial G lp.value.val
    let report := frameReport c even a (check_initial G c _ lp.value.property)
    let S := report.value
    lp.ops+report.ops+(ShortCone.run S.f S.b S.nn).work ≤
      161000000000041001209*s^4*(s.sqrt+1)*L^6+16 := by
  let N := 2+G.nV+G.nE
  let s := 3+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let lp := StrongBackendDispatch.certified G c
  let a := initial G lp.value.val
  let report := frameReport c even a (check_initial G c _ lp.value.property)
  let S := report.value
  have h := initial_parsed_frame_work G hn hm c even
  have cone := frameReport_cone_work c even a (check_initial G c _ lp.value.property)
  have ns : N≤s := by dsimp [N,s]; omega
  have ll : 1+Nat.clog 2 N≤L := Nat.add_le_add_left (Nat.clog_mono_right 2 ns) 1
  have lp' : 0<L := by dsimp [L];omega
  have pow : (1+Nat.clog 2 N)^4 ≤ L^6 :=
    (Nat.pow_le_pow_left ll 4).trans (Nat.pow_le_pow_right lp' (by decide : 4≤6))
  have scalar : 41000000*N^4≤41000000*s^4*(s.sqrt+1) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ns 4)).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
  change (ShortCone.run S.f S.b S.nn).work≤41000000*N^4*(1+Nat.clog 2 N)^4 at cone
  change lp.ops+report.ops≤161000000000000001209*s^4*(s.sqrt+1)*L^6+16 at h
  apply (Nat.add_le_add h (cone.trans (Nat.mul_le_mul scalar pow))).trans_eq
  ring

end SparseCapacityReduction
end Multiflow.DoubleClique
