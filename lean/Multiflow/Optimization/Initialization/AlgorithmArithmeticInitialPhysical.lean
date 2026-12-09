import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialCircuit
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialTolerance
import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticBasis

/-! Specialization of the boxed feasibility reduction to the actual initial
six-commodity equality system, with one unused-capacity slack for each physical
edge. The anchor is an exact solution of the affine equations. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open AlgorithmCertificate.LP AlgorithmArithmetic.Residue Finset
variable (G : Instance)

def physicalColumns := (columns G).map Column.arc ++ (List.finRange G.nE).map Column.slack
abbrev Width := (physicalColumns G).length

@[simp] theorem width_eq : Width G=13*G.nE := by
  simp only [Width,physicalColumns,List.length_append,List.length_map,columns_length,List.length_finRange]
  omega

def rowValue (r : Row G) (x : Vec (Width G)) : ℚ :=
  ∑ i,(((physicalColumns G).get i).entry r:ℚ)*x i

def solves (x : Vec (Width G)) := ∀ r : Row G,rowValue G r x=(r.rhs:ℚ)
def kernel (w : Vec (Width G)) := ∀ r : Row G,rowValue G r w=0
def feasible := ∃ x : Vec (Width G),solves G x ∧ ∀ i,0≤x i

theorem row_add (r : Row G) (x w : Vec (Width G)) :
    rowValue G r (fun i=>x i+w i)=rowValue G r x+rowValue G r w := by
  simp only [rowValue,mul_add,sum_add_distrib]

theorem row_sub (r : Row G) (x w : Vec (Width G)) :
    rowValue G r (fun i=>x i-w i)=rowValue G r x-rowValue G r w := by
  simp only [rowValue,mul_sub,sum_sub_distrib]

theorem affine_iff (d : Vec (Width G)) (affine : solves G d) :
    affineFeasible (kernel G) d ↔ feasible G := by
  constructor
  · rintro ⟨w,hw,hpos⟩
    exact ⟨_,fun r=>by rw [row_add,affine r,hw r,add_zero],hpos⟩
  · rintro ⟨x,hx,hn⟩
    refine ⟨fun i=>x i-d i,fun r=>by rw [row_sub,hx r,affine r,sub_self],fun i=>?_⟩
    change 0≤d i+(x i-d i)
    linarith [hn i]

/-- The only external hypothesis here is the existence of one suitably close
feasible shift. The box and reduced rows have already been constructed. -/
theorem boxed_feasibility (d : Vec (Width G)) (affine : solves G d) (K : ℚ) (kp : 0≤K)
    (near : Proximity (kernel G) d (K*mass d)) :
    boxedFeasible (kernel G) d (K*mass d) ↔ feasible G :=
  (boxed_iff _ _ _ (mul_nonneg kp (mass_nonneg d)) near).trans (affine_iff G d affine)

theorem coordinates_le (d : Vec (Width G)) (R : ℚ) :
    Fintype.card (Index d R) ≤ 39*G.nE := by
  apply (rows_le d R).trans
  rw [width_eq];omega

/-- If τ vanishes the actual affine anchor is already the desired point. -/
theorem zero_case (d : Vec (Width G)) (affine : solves G d) (zero : mass d=0) :
    feasible G := ⟨d,affine,(mass_zero_iff _).mp zero⟩

/-- Decode a relative-error auxiliary output to an original approximate flow
and slack vector satisfying all six systems of conservation equations and the
shared-capacity equalities, still in the original column order. -/
theorem decode_relative (d : Vec (Width G)) (affine : solves G d) (K ε : ℚ) (k : 1≤K)
    (eps : 0<ε) (small : ε≤K) (tau : 0<mass d)
    (p y : Box d (K*mass d)) (foot : PerpendicularFoot (anchor d (K*mass d)) p)
    (eqs : Equations (kernel G) d (K*mass d) y) (err : mass y≤relative (Width G) K ε*l1 p) :
    let x := fun i=>d i+decode y i
    solves G x ∧ mass x<ε*mass d ∧ ∀ i,|x i-d i|≤(2*K+ε)*mass d := by
  obtain ⟨hw,hm,close⟩ := recover_relative (kernel G) d K ε k eps small tau p y foot eqs err
  refine ⟨fun r=>by rw [row_add,affine r,hw r,add_zero],hm,fun i=>?_⟩
  simpa only [add_sub_cancel_left] using close i

end Multiflow.AlgorithmArithmetic.InitialBox.Physical
