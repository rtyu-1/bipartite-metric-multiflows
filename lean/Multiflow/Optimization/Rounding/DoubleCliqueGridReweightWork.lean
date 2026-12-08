import Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
import Multiflow.Optimization.Pricing.DoubleCliqueSparseInitialWork
import Multiflow.Optimization.FlowRecovery.DoubleCliquePhysicalOptimumWork

/-! Test the physical optimal path table at a requested denominator before
recursing. The same strong certificate can be handed to the fallback. -/
namespace Multiflow.DoubleClique.GridReweight
open GeneratorAssembly Multiflow.AlgorithmArithmeticCG Island.EdgePriceQuery
open private append_setup from Multiflow.Optimization.Pricing.DoubleCliqueSparseInitialWork
variable {n m k : ℕ} {G : Network n m}

def original (hk : 0<k) (G : Network n m) (c : Fin G.nE → ℕ) : Work (Option (Output G c k)) :=
  let a := StrongBackendDispatch.certified G c
  let convert := attempt hk c a.value.val a.value.property
  ⟨convert.value,a.ops+convert.ops⟩

/-- The fast test includes original-graph optimization, parsing, and
multiplicity conversion, independent of the bit lengths of the capacities. -/
theorem original_work (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE → ℕ) :
    let s := 3+G.nV+G.nE
    (original hk G c).ops ≤ (161000000000000000000+(150+30*k))*
        s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^6+16 := by
  let a := StrongBackendDispatch.certified G c
  let t := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 t
  have tp : 1≤t := by dsimp [t]; omega
  have lp : 1≤l := by dsimp [l]; omega
  have v : G.nV+1≤t := by dsimp [t]; omega
  have e : G.nE≤t := by dsimp [t]; omega
  have classes : LaneClass.count n m≤6*t := by
    have terms : n+m ≤ G.nV := by
      simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
    have ln := Nat.log2_le_self n
    have lm := Nat.log2_le_self m
    unfold LaneClass.count OptimizedPricing.SparseNewton.k
    dsimp [t]
    omega
  have num : a.value.val.paths.length≤6*t^2 := calc
    _ ≤ LaneClass.count n m*G.nE := StrongBackendDispatch.positive_length hn hm c
    _ ≤ (6*t)*t := Nat.mul_le_mul classes e
    _ = _ := by ring
  have bound := attempt_work hk c a.value.val a.value.property
  have four : t^2 ≤ t^4 := Nat.pow_le_pow_right tp (by decide)
  have one : 1≤t^4 := one_le_pow₀ tp
  have t4 : t≤t^4 := by simpa using Nat.pow_le_pow_right tp (by decide : 1≤4)
  have v4 : G.nV≤t^4 := (by omega : G.nV≤t).trans t4
  have paths : a.value.val.paths.length+1 ≤ 7*t^4 := by omega
  have parse := Nat.mul_le_mul num (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left v 2))
  have post := Nat.mul_le_mul_left (3*(k+1)+1) paths
  have together : (attempt hk c a.value.val a.value.property).ops ≤ (150+30*k)*t^4 := calc
    _ ≤ _ := bound
    _ ≤ t^4 + (6*t^2)*(18*t^2)+(3*(k+1)+1)*(7*t^4) :=
      Nat.add_le_add (Nat.add_le_add v4 parse) post
    _ ≤ (150+30*k)*t^4 := by nlinarith [Nat.zero_le (k*t^4)]
  change a.ops+(attempt hk c a.value.val a.value.property).ops ≤ _
  exact append_setup G c _ (150+30*k) (together.trans (Nat.le_mul_of_pos_right _ lp))

open StrongBackendDispatch
open private square_bound from Multiflow.Optimization.FlowRecovery.DoubleCliquePhysicalOptimumWork

/-- Original-input bound for optimizing the flow and testing its prescribed
denominator, including reading all physical rows. Every returned table
carries optimality and its exact common grid in the output type. -/
theorem original_work_sq (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE → ℕ) :
    let N := 2+G.nV+G.nE
    (original hk G c).ops^2 ≤
      2^23*(161000000000000000000+(150+30*k)+16)^2*N^9*(1+Nat.clog 2 N)^12 := by
  exact square_bound _ _ _ _ (by omega) (by omega) (original_work hn hm hk G c)

end Multiflow.DoubleClique.GridReweight
