import Multiflow.Complexity.Registers.DoubleCliqueStreamingPivotInput
import Multiflow.Complexity.Pricing.DoubleCliqueBasisCompletionInputBounds
import Multiflow.Algorithm.TightEdgePaths.DoubleCliquePhysicalLoadExecution

/-! The physical-capacity fallback first forms and filters its path/slack
pool. The resulting weights feed the insertion stream. The same returned
basis is completed by the physical slack tests, including zero-weight writes. -/
namespace Multiflow.DoubleClique.PhysicalBasisExecution

open CapacityRays GeneratorAssembly ProjectionArithmeticExecution
open StreamingPivotExecution (Bounded)
open private CapacityReduction.finishStart from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction
open private positiveRows from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
open private asPhysical Filled.basis oneSlack appendSlack fillAxes from Multiflow.Optimization.Pricing.DoubleCliqueMeasuredCapacityBasis
open private positive from Multiflow.Complexity.Pricing.DoubleCliqueBasisCompletionExecution
open private Position Position.inside Position.outside locate from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private ProjectionArithmeticExecution.each ProjectionArithmeticExecution.work_append
  ProjectionArithmeticExecution.work_cons ProjectionArithmeticExecution.work_each from Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution
open private StreamingPivotExecution.cat StreamingPivotExecution.allCells StreamingPivotExecution.small from Multiflow.Complexity.Registers.DoubleCliqueStreamingPivotInput
open InputPolynomial (numdenWidth)
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private def paths (d : ℕ) : Counts G → Pool G × List Op
  | [] => ([],[])
  | (p,z)::ps =>
    let tail := paths d ps
    (((.path p,(z:ℚ)/d)::tail.1),[.cast z,.cast d,.div (z:ℚ) (d:ℚ)]++tail.2)

private def slacks (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) : List (Fin G.nE) → Pool G × List Op
  | [] => ([],[])
  | e::es =>
    let t := RawPaths.loadUnits ps e
    let x := (t:ℚ)/d
    let y := (c e:ℚ)-x
    let tail := slacks c d ps es
    (((.slack e,y/2)::tail.1),[.cast t,.cast d,.div (t:ℚ) (d:ℚ),.cast (c e),
      .sub (c e:ℚ) x,.div y 2]++tail.2)

private def positives : Pool G → Pool G × List Op
  | [] => ([],[])
  | z::zs =>
    let tail := positives zs
    (if 0<z.2 then z::tail.1 else tail.1,.less 0 z.2::tail.2)

private def make (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) : Pool G × List Op :=
  let a := paths d ps
  let b := slacks c d ps (List.finRange G.nE)
  let out := positives (a.1++b.1)
  (out.1,a.2++b.2++out.2)

private theorem path_value (d : ℕ) (ps : Counts G) : (paths d ps).1=pathRows d ps := by
  induction ps with
  | nil => rfl
  | cons z ps ih => rcases z with ⟨p,z⟩; simp only [paths,ih,pathRows,List.map_cons]

private theorem slack_value (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (es : List (Fin G.nE)) :
    (slacks c d ps es).1=es.map (fun e => (.slack e,slackAmount c d ps e)) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [slacks,slackAmount,List.map_cons,ih]

private theorem pos_value (xs : Pool G) : (positives xs).1=positiveRows xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih => by_cases h : 0<z.2 <;> simp [positives,positiveRows,ih,h]

private theorem made (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) :
    (make c d ps).1=positiveRows (pool c d ps) := by
  simp only [make,path_value,slack_value,pos_value,pool]

private theorem outside (B : BasisPool G c l) (e : Fin G.nE)
    (h : (BasisProjectionExecution.run (asPhysical B) (.slack e)).1 = none) :
    vec (.slack e) ∉ B.space := by
  rw [BasisProjectionExecution.value] at h
  cases p : (locate (asPhysical B) (.slack e)).1 with
  | outside fresh => exact fresh
  | inside _ _ => simp [p,BasisProjectionExecution.output] at h

private def axis (B : BasisPool G c l) (e : Fin G.nE) : BasisPool G c l × List Op :=
  let test := BasisProjectionExecution.run (asPhysical B) (.slack e)
  match h : test.1 with
  | some _ => (B,test.2)
  | none =>
    let b := Filled.basis (appendSlack B e (outside B e h))
    (b,test.2++ProjectionArithmeticExecution.each (fun i => [.entry (b.weight i)]))

private theorem axis_value (B : BasisPool G c l) (e : Fin G.nE) :
    (axis B e).1=Filled.basis (oneSlack B e).value := by
  unfold axis oneSlack
  dsimp only
  cases h : (locate (asPhysical B) (.slack e)).1 with
  | inside q eq =>
    have test := (BasisProjectionExecution.value (asPhysical B) (.slack e)).trans
      (congrArg (BasisProjectionExecution.output _ _) h)
    simp only [BasisProjectionExecution.output] at test
    split
    · rfl
    · rename_i conflict
      rw [test] at conflict
      contradiction
  | outside fresh =>
    have test := (BasisProjectionExecution.value (asPhysical B) (.slack e)).trans
      (congrArg (BasisProjectionExecution.output _ _) h)
    simp only [BasisProjectionExecution.output] at test
    split
    · rename_i conflict
      rw [test] at conflict
      contradiction
    · rfl

private def axes (B : BasisPool G c l) : List (Fin G.nE) → BasisPool G c l × List Op
  | [] => (B,[])
  | e::es =>
    let a := axis B e
    let rest := axes a.1 es
    (rest.1,a.2++rest.2)

private theorem axes_value (B : BasisPool G c l) (es : List (Fin G.nE)) :
    (axes B es).1=Filled.basis (fillAxes B es).value := by
  induction es generalizing B with
  | nil => rfl
  | cons e es ih => simp only [axes,ih,axis_value,fillAxes]

private def startFrom (B : BasisPool G c l) (t : SupportPivot.Basis G) (same : t=asPhysical B) :
    BasisPool G c l :=
  ⟨t.size,t.ray,t.weight,t.nonnegative,by subst t; exact B.capacity,
    by subst t; exact B.tight,t.independent⟩

private theorem start_value (B : BasisPool G c l) (t : SupportPivot.Basis G) (same : t=asPhysical B) :
    startFrom B t same = B := by subst t; cases B; rfl

private theorem positive_value (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G)
    (valid : Feasible G c (interpret d ps)) (nn : ∀ z∈(make c d ps).1,0≤z.2) :
    (StreamingPivotExecution.run (make c d ps).1 nn).1=(positive c d ps valid).basis := by
  have congruent (src dst : Pool G) (h : src=dst) (ns : ∀ z∈src,0≤z.2) (nt : ∀ z∈dst,0≤z.2) :
      (SupportPivot.solve src ns).basis=(SupportPivot.solve dst nt).basis := by subst dst; rfl
  exact (StreamingPivotExecution.value _ nn).trans (congruent _ _ (made c d ps) _ _)

def run (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps)=dualCost G c l) : BasisPool G c l × List Op :=
  let input := make c d ps
  let nn : ∀ z∈input.1,0≤z.2 := by
    rw [show input.1=positiveRows (pool c d ps) from made c d ps]
    exact fun z hz => le_of_lt (of_decide_eq_true (List.mem_filter.mp hz).2)
  let reduced := StreamingPivotExecution.run input.1 nn
  let seed := BasisCompletionExecution.starting c d ps l valid adm opt
  let same : reduced.1=asPhysical seed := (positive_value c d ps valid nn).trans (by rfl)
  let out := axes (startFrom seed reduced.1 same) (List.finRange G.nE)
  (out.1,input.2++reduced.2++out.2)

private theorem final_basis (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps)=dualCost G c l) :
    (run c d ps l valid adm opt).1=Filled.basis (fillAxes
      (BasisCompletionExecution.starting c d ps l valid adm opt) (List.finRange G.nE)).value := by
  unfold run
  dsimp only
  rw [start_value,axes_value]

theorem result (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps)=dualCost G c l) :
    let out := (run c d ps l valid adm opt).1
    let real := (measuredBasis c d ps l valid adm opt).value
    ∃ idx : Fin G.nE ≃ Fin out.size, (∀ i,real.ray i=out.ray (idx i)) ∧
      ∀ i,real.weight i=out.weight (idx i) := by
  have old := (BasisCompletionExecution.measured c d ps l valid adm opt).2.2
  dsimp only
  rw [final_basis]
  rw [(BasisCompletionExecution.run_spec _ _).1] at old
  exact old

private theorem setup_cost (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) :
    work (make c d ps).2=ps.length+3*G.nE+(pool c d ps).length := by
  have pathCost (xs : Counts G) : work (paths d xs).2=xs.length := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      rcases z with ⟨p,z⟩
      simp only [paths,ProjectionArithmeticExecution.work_append,ih,List.length_cons]
      change 1+zs.length=zs.length+1
      omega
  have slackCost (es : List (Fin G.nE)) : work (slacks c d ps es).2=3*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [slacks,ProjectionArithmeticExecution.work_append,ih,List.length_cons]
      change 3+3*es.length=3*(es.length+1)
      omega
  have posCost (xs : Pool G) : work (positives xs).2=xs.length := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      simp only [positives,ProjectionArithmeticExecution.work_cons,ih,List.length_cons]
      change 1+zs.length=zs.length+1
      omega
  simp only [make,ProjectionArithmeticExecution.work_append,pathCost,slackCost,posCost,path_value,slack_value,
    List.length_finRange,pool]


/-- Native edge tests and native load additions in the preceding pool scan. -/
def loadWork (ps : Counts G) := ∑ e : Fin G.nE, (PhysicalLoadExecution.run e ps).2.length

private theorem setup_work (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) :
    loadWork ps+work (make c d ps).2 ≤ ps.length+G.nE*(ps.length*(G.nE+3)+4)+(pool c d ps).length := by
  have scans : loadWork ps≤G.nE*(ps.length*(G.nE+1)) := by
    simpa [loadWork] using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => ps.length*(G.nE+1))
      (fun i _ => PhysicalLoadExecution.charge i ps)
  have edge := Nat.mul_le_mul_left ps.length (by omega : G.nE+1≤G.nE+3)
  have slack := Nat.mul_le_mul_left G.nE (by omega : ps.length*(G.nE+1)+3≤ps.length*(G.nE+3)+4)
  rw [Nat.mul_add] at slack
  rw [setup_cost]
  omega

private theorem axis_work (B : BasisPool G c l) (e : Fin G.nE) :
    work (axis B e).2≤(oneSlack B e).ops := by
  have h := BasisProjectionExecution.charge (asPhysical B) (.slack e)
  unfold axis
  dsimp only
  split
  · exact h
  · simp only [ProjectionArithmeticExecution.work_append]
    rw [ProjectionArithmeticExecution.work_each (k:=0) _ (fun _ => rfl),Nat.mul_zero,Nat.add_zero]
    exact h

private theorem axes_work (B : BasisPool G c l) (es : List (Fin G.nE)) :
    work (axes B es).2≤(fillAxes B es).ops := by
  induction es generalizing B with
  | nil => rfl
  | cons e es ih =>
    simp only [axes,fillAxes,ProjectionArithmeticExecution.work_append,axis_value]
    exact Nat.add_le_add (axis_work ..) (ih _)

private theorem reduce_work (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G)
    (valid : Feasible G c (interpret d ps)) (nn : ∀ z∈(make c d ps).1,0≤z.2) :
    work (StreamingPivotExecution.run (make c d ps).1 nn).2≤(positive c d ps valid).ops := by
  have congruent (src dst : Pool G) (h : src=dst) (ns : ∀ z∈src,0≤z.2) (nt : ∀ z∈dst,0≤z.2) :
      (SupportPivot.solve src ns).ops=(SupportPivot.solve dst nt).ops := by subst dst; rfl
  exact (StreamingPivotExecution.charge _ nn).trans_eq (congruent _ _ (made c d ps) _ _)

theorem charge (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps)=dualCost G c l) :
    loadWork ps+work (run c d ps l valid adm opt).2≤(measuredBasis c d ps l valid adm opt).ops := by
  unfold run
  dsimp only
  simp only [ProjectionArithmeticExecution.work_append]
  rw [start_value]
  rw [←Nat.add_assoc,←Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (setup_work ..) (reduce_work c d ps valid _)) (axes_work ..)

/-- The initializer's recorded charge on the very same parsed rows. The
separate parse counter precedes this basis-and-frame charge. -/
theorem setup_charge (c : Fin G.nE → ℕ) (even : InnerEuler G c) (a : CapacityReduction.Fractional G)
    (ok : a.check c=true) (ps : Counts G) (read : RawPaths.parse G a.paths=some ps)
    (feas : Feasible G c (interpret a.pathDen ps)) (adm : Admissible G a.price)
    (opt : value (interpret a.pathDen ps)=dualCost G c a.price) :
    let b := measuredBasis c a.pathDen ps a.price feas adm opt
    (SparseCapacityReduction.prepareCone c even a ok).setup.initOps=b.ops+(measuredStart b.value even).ops := by
  let b := measuredBasis c a.pathDen ps a.price feas adm opt
  have chargeAt (rows : Option (Counts G)) (eq : rows=RawPaths.parse G a.paths) :
      (CapacityReduction.finishStart c even a ok rows eq).ops=b.ops+(measuredStart b.value even).ops := by
    cases rows with
    | none => cases eq.trans read
    | some xs =>
      obtain rfl := Option.some.inj (eq.trans read)
      rfl
  exact chargeAt _ _

end Multiflow.DoubleClique.PhysicalBasisExecution
