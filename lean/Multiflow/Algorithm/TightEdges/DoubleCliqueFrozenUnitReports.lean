import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf

/-! Local unit capacities need only the two-pole road eliminator and, for a
midpoint, one shared minimizing-label query. A saturated center starts the
road eliminator with twice its terminal capacity ceiling. -/
namespace Multiflow.DoubleClique.Island.Frozen.LocalReports

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing EdgePriceQuery
open private separate red_opt liftRows from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports
open private pull from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity
open private swap_ceiling from Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
variable {n m : Nat} {G : Network n m}

private def doubledCeiling (G : Network n m) (c : Fin G.nE → Nat) : Nat :=
  2 * ∑ t, degree G c (G.terminal t)

private theorem pooled_price (hm : 0<m) (c : Fin G.nE → Nat) (sat : Saturates G c)
    (a : Fin n) (half : Tight (redMass G c) a) :
    BoundedQuery.value (G:=Pooling.network G (Pooling.ownerTag a)) (by decide) hm c =
      doubledCeiling G c := by
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let Q := Pooling.network G tag
  obtain ⟨F,feas,full⟩ := sat
  obtain ⟨P,nn,loads,score⟩ := Pooling.project_stock tag F feas.1 (fun x hx pos => by
    have ne := separate feas full a half x hx pos
    exact ⟨ne,Pooling.owner_metric a _ _ ne⟩)
  obtain ⟨J,opt,price⟩ := (BoundedQuery.physical_optimum (G:=Q) (by decide) hm c).1
  obtain ⟨K,lift⟩ := Pooling.lift_stock (G:=G) tag (Pooling.owner_metric a) J
  obtain ⟨kpos,kloads,keq,_⟩ := lift opt.1.1
  have val : value J = terminalCeiling G c := by
    refine le_antisymm ?_ ?_
    · rw [←keq]
      exact value_le_ceiling ⟨kpos,fun e => (kloads e).le.trans (opt.1.2 e)⟩
    · rw [←(ceiling_iff_saturated feas).mpr full,←score]
      exact opt.2 P ⟨nn,fun e => (loads e).trans (feas.2 e)⟩
  rw [val] at price
  exact_mod_cast (show (BoundedQuery.value (G:=Q) (by decide) hm c : ℝ) =
    (doubledCeiling G c : ℝ) by simpa [doubledCeiling,terminalCeiling] using price)

private def unitRed (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (a : Fin n) (half : Tight (redMass G c) a) :
    Work (SmallPartCapacity.Output G c 1) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let Q := Pooling.network G tag
  let out := MidpointGridLeaf.square Q c unit (Pooling.innerEuler G tag c eu)
    (doubledCeiling G c) (pooled_price hm c sat a half)
  let ps := liftRows tag out.value.val
  exact ⟨⟨ps,red_opt a half sat out.value.val out.value.property,grid_interpret 1 (by decide) ps⟩,out.ops⟩

private def unitBlue (hn : 0<n) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (b : Fin m) (half : Tight (blueMass G c) b) :
    Work (SmallPartCapacity.Output G c 1) := by
  let D := swapParts G
  have swapped : Saturates D.network c := by
    obtain ⟨F,valid,paired⟩ := sat
    have vf := (D.feasible c F).mpr valid
    refine ⟨D.stock F,vf,(ceiling_iff_saturated vf).mp ?_⟩
    rw [D.values,swap_ceiling,(ceiling_iff_saturated valid).mpr paired]
  let out := unitRed (G:=D.network) hn c unit (D.innerEuler c eu) swapped b half
  exact ⟨pull D c (by decide) out.value,out.ops⟩

/-- The charge counts the scalar pairing calls actually evaluated. -/
def unitCenterMeasured (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (owner : HasOwner G c) : Work (Checked G c) :=
  let out := match chooseOwner c owner with
    | .inl a => unitRed hm c unit eu sat a.val a.property
    | .inr b => unitBlue hn c unit eu sat b.val b.property
  ⟨saturatedReport c out.value.val out.value.property.1 sat,out.ops⟩

def unitCenter (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (owner : HasOwner G c) : Checked G c :=
  (unitCenterMeasured hn hm c unit eu sat owner).value

/-- One physical price solve provides both the cached pairing objective and
the output dual. The road solver runs on this same unit-capacity graph. -/
def unitSmallMeasured (Q : Network 2 2) (c : Fin Q.nE → Nat) (unit : ∀ e,c e≤1) (eu : InnerEuler Q c) :
    Work (Checked Q c) := by
  let run := BoundedQuery.runPrices c (BoundedQuery.upper c) (BoundedQuery.le_upper c)
  let f := run.value.witness (by decide : 0<2) (by decide : 0<2) c
  let base := bill c f
  let roads := MidpointGridLeaf.square Q c unit eu base rfl
  let ans := BasisAnswer.ofCounts c f 1 roads.value.val
  have opt := roads.value.property
  have attains : value (interpret 1 roads.value.val) = dualCost Q c (lengthOf f.val) := by
    obtain ⟨F,top,price⟩ := (BoundedQuery.physical_optimum (G:=Q) (by decide) (by decide) c).1
    have equal := le_antisymm (opt.2 F top.1) (top.2 _ opt.1)
    have same := bill_cast c f
    change (base : ℝ) = 2 * value F at price
    change (base : ℝ) = 2 * dualCost Q c (lengthOf f.val) at same
    linarith
  have checked := BasisAnswer.ofCounts_check c f 1 roads.value.val (by decide) opt.1 attains
  let r : Report Q := ⟨ans.paths,ans.dualDen,ans.lengths⟩
  exact ⟨⟨r,(Bool.and_eq_true_iff.mp checked).1⟩,run.ops+128*(SparseNewton.QueryBudget.graphSize Q)^2+roads.ops⟩

def unitSmall (Q : Network 2 2) (c : Fin Q.nE → Nat) (unit : ∀ e,c e≤1) (eu : InnerEuler Q c) :
    Checked Q c := (unitSmallMeasured Q c unit eu).value

end Multiflow.DoubleClique.Island.Frozen.LocalReports
