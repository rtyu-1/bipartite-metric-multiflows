import Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameSetup
import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
import Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing

/-! Thin the positive physical path/slack rows using measured pivots, then
test the doubled coordinate axes and adjoin each missing direction at zero
weight. All reductions use the original physical edge rows. -/
namespace Multiflow.DoubleClique.CapacityRays
open GeneratorAssembly Matrix Finset Submodule
open AlgorithmArithmeticCG (Work)
open private Position locate locate_work from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private full_of_axes from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityBasis
open private positiveRows positive_rep from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private def asPhysical (B : BasisPool G c l) : SupportPivot.Basis G :=
  ⟨B.size,B.ray,B.weight,B.nn,B.independent⟩

private structure Filled (B : BasisPool G c l) (es : List (Fin G.nE)) where
  basis : BasisPool G c l
  old : B.space≤basis.space
  spans : ∀ e∈es, vec (Ray.slack e)∈basis.space

private def appendSlack (B : BasisPool G c l) (e : Fin G.nE)
    (out : vec (Ray.slack e) ∉ B.space) : Filled B [e] := by
  let ray : Fin (B.size+1) → Ray G := Fin.cons (Ray.slack e) B.ray
  let rays := Vector.ofFn ray
  let weights := Vector.ofFn (Fin.cons (0:ℚ) B.weight)
  let newRay := fun (i : Fin (B.size+1)) => rays[i]
  let newWeight := fun (i : Fin (B.size+1)) => weights[i]
  have rhead : newRay 0=.slack e := by simp [newRay,rays,ray]
  have rtail (i : Fin B.size) : newRay i.succ=B.ray i := by simp [newRay,rays,ray]
  have whead : newWeight 0=0 := by simp [newWeight,weights]
  have wtail (i : Fin B.size) : newWeight i.succ=B.weight i := by simp [newWeight,weights]
  have ind : LinearIndependent ℚ (fun i => vec (newRay i)) := by
    have eq : (fun i => vec (newRay i))=Fin.cons (vec (.slack e)) (fun j => vec (B.ray j)) := by
      funext i
      exact Fin.cases (by simp [rhead]) (fun j => by simp [rtail]) i
    rw [eq]
    exact linearIndependent_fin_cons.mpr ⟨B.independent,out⟩
  let A : BasisPool G c l := ⟨B.size+1,newRay,newWeight,
    fun i => Fin.cases (by rw [whead]) (fun j => wtail j ▸ B.nn j) i,
    fun f => by rw [Fin.sum_univ_succ]; simpa only [whead,zero_mul,zero_add,wtail,rtail] using B.capacity f,
    fun i => Fin.cases (by rw [whead];simp) (fun j => by rw [wtail,rtail];exact B.tight j) i,ind⟩
  refine ⟨A,span_mono ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,congrArg vec (rtail i)⟩
  · intro f h
    obtain rfl := List.mem_singleton.mp h
    exact subset_span ⟨0,congrArg vec rhead⟩

private def oneSlack (B : BasisPool G c l) (e : Fin G.nE) : Work (Filled B [e]) := by
  let T := asPhysical B
  let test := locate T (.slack e)
  let out : Filled B [e] := match test.1 with
    | .outside fresh => appendSlack B e fresh
    | .inside a rep => ⟨B,le_rfl,by
        intro f h
        obtain rfl := List.mem_singleton.mp h
        apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
        refine ⟨a,?_⟩
        funext i
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using rep i⟩
  exact ⟨out,test.2⟩

private def fillAxes (B : BasisPool G c l) : (es : List (Fin G.nE)) → Work (Filled B es)
  | [] => ⟨⟨B,le_rfl,by simp⟩,0⟩
  | e::es =>
    let cur := oneSlack B e
    let tail := fillAxes cur.value.basis es
    ⟨⟨tail.value.basis,cur.value.old.trans tail.value.old,fun f hf =>
      (List.mem_cons.mp hf).elim (fun eq => eq.symm ▸ tail.value.old (cur.value.spans e List.mem_cons_self))
        (tail.value.spans f)⟩,cur.ops+tail.ops⟩

private theorem fillAxes_work (B : BasisPool G c l) (es : List (Fin G.nE)) :
    (fillAxes B es).ops ≤ es.length*(32*(G.nE+1)^3) := by
  induction es generalizing B with
  | nil => simp [fillAxes]
  | cons e es ih =>
    let cur := oneSlack B e
    have a : cur.ops ≤ 32*(G.nE+1)^3 := locate_work (asPhysical B) (.slack e)
    simpa only [fillAxes,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add a (ih cur.value.basis)

def measuredBasis (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) : Work (FullBasis G c l) := by
  let input := pool c den ps
  let rows := positiveRows input
  have nn := pool_nonnegative c den ps valid
  let reduced := SupportPivot.solve rows (fun z h => nn z (List.mem_filter.mp h).1)
  let b := reduced.basis
  have tight (i : Fin b.size) : (b.ray i).Tight l := by
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp (reduced.source i)
    rw [←eq]
    exact positive_tight c den ps l valid adm opt z (List.mem_filter.mp hz).1
      (of_decide_eq_true (List.mem_filter.mp hz).2)
  let base : BasisPool G c l := ⟨b.size,b.ray,b.weight,b.nonnegative,
    fun e => (reduced.rep e).trans ((positive_rep input nn e).trans (represented_pool c den ps e)),
    fun i _ => tight i,b.independent⟩
  let full := fillAxes base (List.finRange G.nE)
  let P := full.value.basis
  let idx : Fin G.nE ≃ Fin P.size := finCongr (full_of_axes P (fun e => full.value.spans e (List.mem_finRange e))).symm
  let ans : FullBasis G c l := ⟨fun i => P.ray (idx i), fun i => P.weight (idx i),fun i => P.nn _,
    fun e => (idx.sum_comp (fun i => P.weight i*vec (P.ray i) e)).trans (P.capacity e),
    fun i => P.tight _,P.independent.comp _ idx.injective⟩
  let scans := ps.length+G.nE*(ps.length*(G.nE+3)+4)+input.length
  exact ⟨ans,scans+reduced.ops+full.ops⟩

theorem measuredBasis_work (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) :
    (measuredBasis c den ps l valid adm opt).ops ≤ 128*(ps.length+G.nE+1)*(G.nE+1)^3 := by
  let input := pool c den ps
  let rows := positiveRows input
  have nn := pool_nonnegative c den ps valid
  let reduced := SupportPivot.solve rows (fun z h => nn z (List.mem_filter.mp h).1)
  have len : input.length=ps.length+G.nE := by simp [input,pool,pathRows]
  have count : rows.length ≤ input.length := List.length_filter_le ..
  have piv := (SupportPivot.solve_work rows (fun z h => nn z (List.mem_filter.mp h).1)).trans (Nat.mul_le_mul_right _ (count.trans_eq len))
  change reduced.ops ≤ _ at piv
  unfold measuredBasis
  dsimp only
  apply (Nat.add_le_add_left (fillAxes_work _ _) _).trans
  rw [List.length_finRange]
  change ps.length+G.nE*(ps.length*(G.nE+3)+4)+input.length+reduced.ops+G.nE*(32*(G.nE+1)^3) ≤ _
  rw [len]
  nlinarith only [piv,Nat.zero_le ps.length,Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3),
    Nat.zero_le (G.nE^4),Nat.zero_le (ps.length*G.nE),Nat.zero_le (ps.length*G.nE^2),Nat.zero_le (ps.length*G.nE^3)]

end Multiflow.DoubleClique.CapacityRays
