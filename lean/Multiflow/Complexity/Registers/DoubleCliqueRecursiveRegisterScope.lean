import Multiflow.Complexity.Registers.DoubleCliqueRecursivePriceScope
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf

/-! Uniform bounds for the physical Newton registers inside the recursive
unit generator. The same polynomial applies to every iteration, even on a
normalized child of a frozen four-bank problem. -/
namespace Karzanov.DoubleClique.OptimizedPricing.RecursivePriceScope
open Karzanov.AlgorithmArithmeticSparse Karzanov.AlgorithmArithmeticCG
open Island SparseNewton SparseNewton.Barrier SparseNewton.Barrier.RoundedSchedule RecursiveRoundedPriceBits
open private size_bounds from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
open private choose scan_value from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
variable {n m p q : ℕ} {G : Network n m}

abbrev beforeSquare (N : ℕ) := 1000000*(N+1)
def leafSpace (N : ℕ) := 96*(beforeSquare N)^2+beforeSquare N+4

/-- The largest graph used by an unsplit frame, accounting for the
four temporary tags of the corner query. -/
theorem warm_space {N : ℕ} {c : Fin G.nE→ℕ} (frame : Frame N G c) {J : Network n m}
    {z : Fin J.nE→ℕ} (ceiling : ForkTagPotential.size J z≤1+G.nV+11*G.nE) :
    physical J+4≤leafSpace N := by
  have h := warm_room frame ceiling
  unfold leafSpace beforeSquare
  omega

/-- Coordinates at a frozen center are fed to the square solver after
deleting inactive copies, selecting active terminals, and pooling one
color. This follows the actual order in the center reader. -/
theorem frozen_square_input {N : ℕ} {B : Frozen.Instance n m} {U : CutParity.Component B.G B.c}
    {fallback : Terminal n m} (hn : 2≤n) (hm : 2≤m) (P : Frozen.PhysicalBlock B U fallback)
    (room : physical B.G≤60*N) (a b : ℕ)
    (tag : let Q := Frozen.CompactEdges.graph P.graph P.caps
           let T := (ActiveTerminals.prepare Q 1 1).value
           Terminal T.red T.blue→Terminal a b)
    (tags : a+b≤(ActiveTerminals.prepare (Frozen.CompactEdges.graph P.graph P.caps) 1 1).value.size+2) :
    let Q := Frozen.CompactEdges.graph P.graph P.caps
    let T := (ActiveTerminals.prepare Q 1 1).value
    physical (Pooling.network T.graph tag)≤beforeSquare N := by
  let Q := Frozen.CompactEdges.graph P.graph P.caps
  let T := (ActiveTerminals.prepare Q 1 1).value
  have E := UnitCopyRead.edge_count_le P.graph P.caps P.unit
  change Q.nE≤P.graph.nE*1 at E
  have leaf := (frozen_room hn hm P).trans (Nat.mul_le_mul_left 1200 room)
  have v := ActiveTerminals.size_bound Q 1 1
  have sizes := active_room (G:=Q) 1 1
  have eq := pool_room (G:=T.graph) tag
  change a+b≤T.size+2 at tags
  change T.size≤2*Q.nE+1+1 at v
  change physical (Pooling.network T.graph tag)≤_
  rw [eq]
  change physical T.graph≤1+3*Q.nE+1+1 at sizes
  unfold beforeSquare physical at *
  omega

/-- A canonical bank pools one color and copies either budget. Each budget
is bounded by twice the unit capacity before the copies are materialized. -/
theorem canonical_square_input {N : ℕ} (room : physical G≤3*(60*N)+6)
    (tag : Terminal n m→Terminal p q) (tags : p+q≤G.nV+4)
    (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ) (unit : ∀i,c i≤1)
    (fit : ∀i,d false i+d true i≤2*c i) (b : Bool) :
    physical (UnitCopyRead.graph (Pooling.network G tag) (d b))≤beforeSquare N := by
  have cap (i : Fin G.nE) : d b i≤2 := by
    have h := fit i
    have u := unit i
    cases b <;> omega
  let Q := Pooling.network G tag
  have space := pool_room (G:=G) tag
  have H := copies_room (G:=Q) (d b) cap
  exact H.trans (by unfold beforeSquare; change 1+Q.nV+2*G.nE≤_; change physical Q=_ at space; unfold physical at space room; omega)

/-- One normalized square followed by an arbitrary sequence of road
pairings stays in the original root envelope. -/
theorem normalized_road_space {N r : ℕ} (Q : Network 2 r) (c : Fin Q.nE→ℕ)
    (eu : InnerEuler Q c) (unit : ∀i,c i≤1) (room : physical Q≤beforeSquare N)
    {vs roads} (seen : RoadState (BoundedReduction.child c eu) (BoundedReduction.capacity c eu) vs roads) :
    physical (MidpointSquareWork.indexedTopology (BoundedReduction.child c eu) roads)≤leafSpace N := by
  have s := (square_room c eu unit).trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left room 2))
  have t := road_room seen
  unfold leafSpace
  omega

theorem simple_road_space {N r : ℕ} (Q : Network 2 r) (c : Fin Q.nE→ℕ)
    (room : physical Q≤beforeSquare N) {vs roads} (seen : RoadState Q c vs roads) :
    physical (MidpointSquareWork.indexedTopology Q roads)≤leafSpace N := by
  have s := road_room seen
  have b : beforeSquare N≤(beforeSquare N)^2 := Nat.le_self_pow (by decide) _
  unfold leafSpace
  omega

def inputBits (S : ℕ) := lifted S+stateBits S
def matrixBits (S : ℕ) := systemBits (4*lifted S) (inputBits S)
def cgBits (S : ℕ) := TraceBits.traceBits (lifted S) (lifted S) (matrixBits S)

private theorem input_bound {S : ℕ} (space : physical G≤S) :
    (dim G).size+graphBits G≤ inputBits S := by
  have d := (size_bounds G).2.1
  have len : (dim G).size≤dim G := Nat.size_le.mpr Nat.lt_two_pow_self
  exact Nat.add_le_add (len.trans (d.trans (lift_le space))) (state_le space)

private theorem mono_search {a b L H : ℕ} (dim : a≤b) (bits : L≤H) :
    TraceBits.searchBits a a L ≤ TraceBits.searchBits b b H := by
  unfold TraceBits.searchBits TraceBits.increment TraceBits.normBits TraceBits.residualBits TraceBits.solutionBits
  gcongr

private theorem mono_trace {a b L H : ℕ} (dim : a≤b) (bits : L≤H) :
    TraceBits.traceBits a a L≤TraceBits.traceBits b b H := by
  have search := mono_search dim bits
  unfold TraceBits.traceBits TraceBits.reserve TraceBits.denominatorBits TraceBits.productBits
    TraceBits.normBits TraceBits.residualBits TraceBits.solutionBits
  gcongr

private theorem widen_trace {d : ℕ} {h : Product d} {s : State d} {a b : ℕ} (le : a≤b)
    (t : TraceBits.StepTrace h s a) : TraceBits.StepTrace h s b :=
  ⟨fun i => (t.matvec i).widen le,⟨fun i => (t.inner.product i).widen le,
    fun l len => (t.inner.partialSum l len).widen le⟩,⟨fun i => (t.norm.product i).widen le,
    fun l len => (t.norm.partialSum l len).widen le⟩,t.alpha.widen le,t.beta.widen le,
    fun i => (t.scaledSearch i).widen le,fun i => (t.scaledImage i).widen le,
    fun i => (t.recurrentTerm i).widen le,fun i => (t.updatedX i).widen le,
    fun i => (t.updatedR i).widen le,fun i => (t.updatedP i).widen le⟩

/-- The exact divisions, RAM vector updates and running dot products in
all Newton solves of the actual rounded report. The outer bound only
depends on the original physical space, including all bridge levels. -/
theorem cg_registers_of_report {S : ℕ} (space : physical G≤S) (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (rep : ReportTrace G hn hm c) {x q : Karzanov.AlgorithmArithmeticSparse.Vec (dim G)} (call : NewtonCall G c x q) (k : ℕ) (hk : k+1≤dim G) :
    let op := Newton.realize (cgRows G x)
    let rhs := (Newton.rhs (cgRows G x) q).value
    let s := TraceBits.run op rhs k
    s.rho≠0 → TraceBits.StepTrace op s (cgBits S) := by
  have tr : CGTraceAt G x q ((dim G).size+graphBits G) := by
    cases call with
    | cooling j hj => exact rep.coldCG j hj
    | transition => exact rep.switchCG
    | growing j hj => exact rep.hotCG j hj
  have dims := (size_bounds G).2.1.trans (lift_le space)
  have rows := (size_bounds G).2.2.trans (Nat.mul_le_mul_left 4 (lift_le space))
  have mat : systemBits (SparseNewton.rows G).length ((dim G).size+graphBits G)≤matrixBits S := by
    have hi := input_bound space
    unfold matrixBits systemBits
    gcongr
  dsimp only
  intro live
  exact widen_trace (mono_trace dims mat) (tr k hk live)


theorem cg_registers {S : ℕ} (space : physical G≤S) (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (cap : ∀i,c i≤4*G.nE+1) {x q : Karzanov.AlgorithmArithmeticSparse.Vec (dim G)} (call : NewtonCall G c x q) (k : ℕ) (hk : k+1≤dim G) :
    let op := Newton.realize (cgRows G x)
    let rhs := (Newton.rhs (cgRows G x) q).value
    let s := TraceBits.run op rhs k
    s.rho≠0 → TraceBits.StepTrace op s (cgBits S) :=
  cg_registers_of_report space hn hm c (small_query G hn hm c cap) call k hk

/-- The selected list passed to the next physical road solve is also a
candidate in the universally bounded road history. -/
theorem road_chosen {r : ℕ} [NeZero r] {Q : Network 2 r} {c : Fin Q.nE→ℕ}
    {v vs rows child} (o : TwoSide.SmallPartDriver.Ordinary Q v)
    (seen : RoadState Q c (v::vs) rows) (base : ℕ)
    (found : (choose base (TwoSide.SmallPartDriver.options rows v o)).value=some child) :
    RoadState Q c vs child := by
  apply RoadState.candidate o seen
  generalize TwoSide.SmallPartDriver.options rows v o = alts at found ⊢
  unfold choose at found
  split at found
  · simp_all
  · exact List.mem_of_find?_eq_some ((scan_value _ _).symm.trans found)

def prepareBits (S : ℕ) := inputBits S+(4*lifted S+1)*(3*(inputBits S+1)+10)+2

def multiplyBits (S : ℕ) :=
  let K := TraceBits.searchBits (lifted S) (lifted S) (matrixBits S)
  (4*lifted S+1)*(4+3*(K+1)+2*(3*(inputBits S+1)+6))+1

def initialDotBits (S : ℕ) := (3*matrixBits S+1)*(lifted S+1)

/-- Every row prefix of the sparse right-hand side and Hessian multiply,
including divisions by the slack and the squared slack. -/
theorem sparse_root_registers_of_report {S : ℕ} (space : physical G≤S) (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (rep : ReportTrace G hn hm c) {x q : Karzanov.AlgorithmArithmeticSparse.Vec (dim G)} (call : NewtonCall G c x q)
    (k : ℕ) (hk : k≤dim G) (r : Constraint (dim G)) (hr : r∈rows G) (u t : ℕ) (j : Fin (dim G)) :
    let rs := (prepare x (rows G)).value
    let s := (minus (gather x r.terms 0).value r.rhs).value
    let inv := (quotient 1 s).value
    let y := (Newton.rhs (rs.take u) q).value
    let op := Newton.realize (cgRows G x)
    let b := (Newton.rhs (cgRows G x) q).value
    let v := (TraceBits.run op b k).p
    let sq := (times (slack r x) (slack r x)).value
    let w := (quotient (gather v r.terms 0).value sq).value
    let v' := (Newton.realize (rs.take u) v).value
    (Fits (prepareBits S) (-q[j.val]) ∧ Fits (prepareBits S) (gather x (r.terms.take t) 0).value ∧
      Fits (prepareBits S) s ∧ Fits (prepareBits S) inv ∧ Fits (prepareBits S) y[j.val] ∧
      Fits (prepareBits S) (scatter inv (r.terms.take t) y).value[j.val]) ∧
    TraceBits.DotTrace b b (initialDotBits S) ∧
    (Fits (multiplyBits S) (gather v (r.terms.take t) 0).value ∧ Fits (multiplyBits S) sq ∧
      Fits (multiplyBits S) w ∧ Fits (multiplyBits S) v'[j.val] ∧
      Fits (multiplyBits S) (scatter w (r.terms.take t) v').value[j.val]) := by
  obtain ⟨rhs,dot,prod⟩ := sparse_registers G hn hm c rep call k hk r hr u t j
  let L := (dim G).size+graphBits G
  let M := (rows G).length
  let H := systemBits M L
  let K := TraceBits.searchBits (dim G) (dim G) H
  have dims := (size_bounds G).2.1.trans (lift_le space)
  have rr : M≤4*lifted S := (size_bounds G).2.2.trans (Nat.mul_le_mul_left 4 (lift_le space))
  have hi : L≤ inputBits S := input_bound space
  have mat : H≤matrixBits S := by unfold H matrixBits systemBits; gcongr
  have search : K≤TraceBits.searchBits (lifted S) (lifted S) (matrixBits S) := mono_search dims mat
  have hT : L+(M+1)*(3*(L+1)+10)+2≤prepareBits S := by unfold prepareBits; gcongr
  have hV : (M+1)*(4+3*(K+1)+2*(3*(L+1)+6))+1≤multiplyBits S := by unfold multiplyBits; dsimp only; gcongr
  have hD : (3*H+1)*(dim G+1)≤ initialDotBits S := by unfold initialDotBits; gcongr
  exact ⟨⟨rhs.1.widen hT,rhs.2.1.widen hT,rhs.2.2.1.widen hT,rhs.2.2.2.1.widen hT,
    rhs.2.2.2.2.1.widen hT,rhs.2.2.2.2.2.widen hT⟩,
    ⟨fun i => (dot.product i).widen hD,fun xs len => (dot.partialSum xs len).widen hD⟩,
    prod.1.widen hV,prod.2.1.widen hV,prod.2.2.1.widen hV,prod.2.2.2.1.widen hV,prod.2.2.2.2.widen hV⟩

theorem sparse_root_registers {S : ℕ} (space : physical G≤S) (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (cap : ∀i,c i≤4*G.nE+1) {x q : Karzanov.AlgorithmArithmeticSparse.Vec (dim G)} (call : NewtonCall G c x q)
    (k : ℕ) (hk : k≤dim G) (r : Constraint (dim G)) (hr : r∈rows G) (u t : ℕ) (j : Fin (dim G)) :
    let rs := (prepare x (rows G)).value
    let s := (minus (gather x r.terms 0).value r.rhs).value
    let inv := (quotient 1 s).value
    let y := (Newton.rhs (rs.take u) q).value
    let op := Newton.realize (cgRows G x)
    let b := (Newton.rhs (cgRows G x) q).value
    let v := (TraceBits.run op b k).p
    let sq := (times (slack r x) (slack r x)).value
    let w := (quotient (gather v r.terms 0).value sq).value
    let v' := (Newton.realize (rs.take u) v).value
    (Fits (prepareBits S) (-q[j.val]) ∧ Fits (prepareBits S) (gather x (r.terms.take t) 0).value ∧
      Fits (prepareBits S) s ∧ Fits (prepareBits S) inv ∧ Fits (prepareBits S) y[j.val] ∧
      Fits (prepareBits S) (scatter inv (r.terms.take t) y).value[j.val]) ∧
    TraceBits.DotTrace b b (initialDotBits S) ∧
    (Fits (multiplyBits S) (gather v (r.terms.take t) 0).value ∧ Fits (multiplyBits S) sq ∧
      Fits (multiplyBits S) w ∧ Fits (multiplyBits S) v'[j.val] ∧
      Fits (multiplyBits S) (scatter w (r.terms.take t) v').value[j.val]) :=
  sparse_root_registers_of_report space hn hm c (small_query G hn hm c cap) call k hk r hr u t j

end Karzanov.DoubleClique.OptimizedPricing.RecursivePriceScope
