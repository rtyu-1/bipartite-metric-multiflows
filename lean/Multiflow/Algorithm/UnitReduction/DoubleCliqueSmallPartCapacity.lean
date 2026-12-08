import Multiflow.Algorithm.Recursion.DoubleCliqueAlgorithmCorrect
import Multiflow.Model.TerminalMetrics.DoubleCliquePaddingRead
import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineHalf

/-! Sharp grids for the small terminal parts. The normalized two-pole solver
constructs original-ID integer paths. A padded or transposed network keeps
all physical edge IDs, so each returned count can be pulled back unchanged. -/
namespace Multiflow.DoubleClique.SmallPartCapacity

open AlgorithmCorrect GeneratorAssembly Island
open private fractional fractional_ok from Multiflow.Algorithm.Recursion.DoubleCliqueAlgorithmCorrect
variable {n m p q k : ℕ} {G : Network n m}

abbrev Output (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) :=
  {ps : Counts G // Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps)}

private def units {r : ℕ} (hr : 0 < r) (lp : LP) (ok : Checked lp) : BoundedReduction.UnitSolver 2 r 1 :=
  fun H b normal =>
    let ans := TwoSide.SmallPartDriver.construct hr (lp · ·) (fun U d => ok U d) H b normal
    ⟨ans.val,ans.property.1⟩

def twoEuler {r : ℕ} (hr : 0 < r) (lp : LP) (ok : Checked lp)
    (G : Network 2 r) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) : Output G c 1 :=
  CapacityReduction.solveEuler c eu (by decide) (fractional (lp G c)) (fractional_ok lp ok c)
    (BoundedReduction.ofUnitSolver (units hr lp ok))

def twoGeneral {r : ℕ} (hr : 0 < r) (lp : LP) (ok : Checked lp)
    (G : Network 2 r) (c : Fin G.nE → ℕ) : Output G c 2 :=
  CapacityReduction.solveGeneral (k:=1) c (by decide)
    (fractional (lp G (doubleCapacity (G:=G) c))) (fractional_ok lp ok _)
    (BoundedReduction.ofUnitSolver (units hr lp ok))

private def pull (D : Padding G p q) (c : Fin G.nE → ℕ) (hk : 0 < k)
    (out : Output D.network c k) : Output G c k := by
  let paths := out.val.map (fun z => (D.unroute z.1,z.2))
  have roundtrip : D.stock (interpret k paths) = interpret k out.val := by
    simp only [Padding.stock, paths, interpret,List.map_map]
    apply List.map_congr_left
    intro a _
    exact Prod.ext (D.route_unroute a.1) rfl
  have feas := (D.feasible c (interpret k paths)).mp (roundtrip ▸ out.property.1.1)
  refine ⟨paths,⟨feas, fun F hF => ?_⟩,grid_interpret k hk paths⟩
  have top := out.property.1.2 (D.stock F) ((D.feasible c F).mpr hF)
  simpa only [←roundtrip, D.values] using top

private def row {a b : ℕ} (positive : 0 < a) (small : a ≤ 2)
    (solve : (H : Network 2 b) → (c : Fin H.nE → ℕ) → Output H c k) (hk : 0 < k)
    (G : Network a b) (c : Fin G.nE → ℕ) : Output G c k := by
  by_cases h : a = 1
  · subst a
    let D := addLeft G
    exact pull D c hk (solve D.network c)
  · obtain rfl : a = 2 := by omega
    exact solve G c

private def eulerRow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (small : a ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network a b) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) :
    Output G c 1 := by
  by_cases h : a = 1
  · subst a
    let D := addLeft G
    exact pull D c (by decide) (twoEuler hb lp ok D.network c (D.innerEuler c eu))
  · obtain rfl : a = 2 := by omega
    exact twoEuler hb lp ok G c eu

def solveEuler (hn : 0 < n) (hm : 0 < m) (small : min n m ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) : Output G c 1 :=
  if h : n ≤ 2 then eulerRow hn hm h lp ok G c eu
  else let D := swapParts G
       pull D c (by decide) (eulerRow hm hn (by omega) lp ok D.network c (D.innerEuler c eu))

private def half (hn : 0 < n) (hm : 0 < m) (small : min n m ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) : Output G c 2 :=
  if h : n ≤ 2 then row hn h (twoGeneral hm lp ok) (by decide) G c
  else let D := swapParts G
       pull D c (by decide) (row hm (by omega) (twoGeneral hn lp ok) (by decide) D.network c)

/-- At most three terminals give a line metric, so round the signed half-grid
flow to an integral one.
For all other small parts the general grid is a half-unit. -/
def solveGeneral (hn : 0 < n) (hm : 0 < m) (small : min n m ≤ 2)
    (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) :
    Output G c (if n+m ≤ 3 then 1 else 2) :=
  let out := half hn hm small lp ok G c
  if line : n+m ≤ 3 then
    let ans := LineFlow.roundCounts LineFlow.shortScore (LineFlow.shortScore_metric hn hm line)
      out.val c out.property.1
    ⟨ans.val,by simpa only [if_pos line] using ans.property⟩
  else ⟨out.val,by simpa only [if_neg line] using out.property⟩

/-- At most three terminals need at most one integral path record per physical edge. -/
theorem solveGeneral_length_of_line (hn : 0 < n) (hm : 0 < m) (small : min n m ≤ 2)
    (line : n+m ≤ 3) (lp : LP) (ok : Checked lp) (G : Network n m) (c : Fin G.nE → ℕ) :
    (solveGeneral hn hm small lp ok G c).val.length ≤ G.nE := by
  let out := half hn hm small lp ok G c
  simpa only [solveGeneral,dif_pos line] using
    LineFlow.roundCounts_length LineFlow.shortScore (LineFlow.shortScore_metric hn hm line)
      out.val c out.property.1

end Multiflow.DoubleClique.SmallPartCapacity
