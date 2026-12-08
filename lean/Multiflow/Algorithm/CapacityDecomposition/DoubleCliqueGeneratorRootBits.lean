import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameHistory
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOriginalSolver
import Multiflow.Complexity.Registers.DoubleCliqueCapacityDecompositionBits
import Multiflow.Complexity.Registers.DoubleCliqueRecursiveRegisterScope

/-! A retained generator carries a multiplicity in binary. A live tail makes
one unit call on a sparse graph, regardless of that multiplicity. Follow the
grid test, the tail test and the positive-arity padding to record the actual
large-arity input, with its sizes expressed in terms of the original network. -/

namespace Multiflow.DoubleClique.GeneratorRootBits

open GeneratorAssembly CapacityRays GeneratorChannels RawPaths ClassifiedOriginal
open Island SparseCapacityReduction PositivePadding
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open private unitSolver pieceWith assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private indexed_eq from Multiflow.Algorithm.Recursion.DoubleCliquePositiveArity
open private edge_bits from Multiflow.Complexity.Registers.DoubleCliqueFinalOutputBits
open private size_of_grid_count from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
variable {n m p : ℕ} {G : Network n m} {l : Fin G.nE → ℝ} {c : Fin G.nE → ℕ}

def RootCall.run (x : RootCall) (backend : PositiveArity.Large) :=
  backend x.largeRed x.largeBlue x.graph x.capacity x.normal

/-- The wide branch and the exceptional branch of the published unit adapter. -/
def dispatch (hn : 0<n) (hm : 0<m) (H : Network n m) (d : Fin H.nE → ℕ)
    (normal : UnitFour H d) : RootCall :=
  if wide : 3≤n ∧ 3≤m then ⟨n,m,wide.1,wide.2,H,d,normal⟩
  else
    let view := raise hn hm H
    ⟨m+2,n+2,by omega,by omega,view.toPadding.network,d,view.normal d normal⟩

private theorem dispatch_congr (hn : 0<n) (hm : 0<m) (H : Network n m) (d : Fin H.nE → ℕ)
    (normal : UnitFour H d) (f g : PositiveArity.Large)
    (eq : (dispatch hn hm H d normal).run f = (dispatch hn hm H d normal).run g) :
    PositiveArity.unit hn hm f H d normal = PositiveArity.unit hn hm g H d normal := by
  let agrees (q : RootCall) := q.run f=q.run g
  change agrees (dispatch hn hm H d normal) at eq
  by_cases wide : 3≤n ∧ 3≤m
  · rw [dispatch,dif_pos wide] at eq
    simpa only [PositiveArity.unit,dif_pos wide] using eq
  · rw [dispatch,dif_neg wide] at eq
    dsimp only [agrees,RootCall.run] at eq
    simp only [PositiveArity.unit,dif_neg wide,indexed_eq,eq]

private theorem dispatch_width (hn : 0<n) (hm : 0<m) (H : Network n m) (d : Fin H.nE → ℕ)
    (normal : UnitFour H d) :
    let x := dispatch hn hm H d normal
    x.graph.nE=H.nE ∧ x.graph.nV≤H.nV+4 := by
  unfold dispatch
  split
  · exact ⟨rfl,by dsimp; omega⟩
  · exact ⟨rfl,(raise_size hn hm H).le⟩

def pieceCall (hn : 0<n) (hm : 0<m) (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    Option RootCall :=
  if rewardUnits (ReserveCore.tails g.den g.paths)=0 then none
  else some (dispatch hn hm (FourGraph G g (unitRows g)) (FourCap G g (unitRows g)) (piece_four_spec g adm).1)

def onCone (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :=
  r.pieces.filterMap fun w => pieceCall hn hm w.piece adm

/-- Used by the recursive queue and every probe derived from it. -/
def rootSize (G : Network n m) := 12*(childDimension G+5)

structure RootBound (G : Network n m) (x : RootCall) : Prop where
  verticesEdges : 2+x.graph.nV+x.graph.nE ≤ childDimension G+4
  queueWidth : 1+x.graph.nV+11*x.graph.nE ≤ rootSize G
  edgeCapacity : ∀ e, x.capacity e ≤ 1
  total : (∑ e,x.capacity e) ≤ x.graph.nE
  capacityEncoding : PathBitSize.capacityBits x.capacity ≤ 2*x.graph.nE
  score : BridgeMassOrder.score x.graph x.capacity ≤ rootSize G

theorem onCone_bound (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S)
    (adm : Admissible G l) :
    (onCone hn hm r adm).length≤G.nE ∧ ∀ x ∈ onCone hn hm r adm, RootBound G x := by
  refine ⟨(List.length_filterMap_le ..).trans (r.size S),?_⟩
  intro x mem
  obtain ⟨w,_,hw⟩ := List.mem_filterMap.mp mem
  unfold pieceCall at hw
  split at hw
  · contradiction
  · obtain rfl := Option.some.inj hw
    let H := FourGraph G w.piece (unitRows w.piece)
    let d := FourCap G w.piece (unitRows w.piece)
    let normal := (piece_four_spec w.piece adm).1
    let x := dispatch hn hm H d normal
    have ds : x.graph.nE=H.nE ∧ x.graph.nV≤H.nV+4 := dispatch_width hn hm H d normal
    have dims : 2+H.nV+H.nE≤childDimension G := piece_child_dimension w.piece adm
    have size : 2+x.graph.nV+x.graph.nE≤childDimension G+4 := by omega
    have width : 1+x.graph.nV+11*x.graph.nE ≤ rootSize G := by unfold rootSize; omega
    have total : (∑ e,x.capacity e) ≤ x.graph.nE :=
      (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => x.normal.1 e)).trans_eq (by simp)
    refine ⟨size,width,x.normal.1,total,?_,?_⟩
    · calc
        PathBitSize.capacityBits x.capacity ≤ ∑ _e : Fin x.graph.nE, 2 := by
          apply Finset.sum_le_sum
          intro e _
          have one : (x.capacity e).size ≤ (1:ℕ).size := Nat.size_le_size (x.normal.1 e)
          change 1+(x.capacity e).size ≤ 2
          norm_num at one
          omega
        _ = 2*x.graph.nE := by simp [Nat.mul_comm]
    · have ord := ForkTagPotential.mass_le x.graph x.capacity
      rw [ForkTagPotential.mass_eq] at ord
      change BridgeMassOrder.score x.graph x.capacity≤rootSize G
      unfold BridgeMassOrder.score
      omega

/-- This generator's share of every physical edge is already covered by
the original capacity, including during the preliminary doubling pass. -/
theorem piece_capacities {src : Fin G.nE → ℕ} (small : ∀ e, c e≤2*src e)
    {S : Start G c l p} (w : WeightedPiece S) :
    (∃ e, w.copies≤2*src e) ∧ ∀ e, w.piece.capacity e ≤ w.copies*w.piece.capacity e ∧
      w.copies*w.piece.capacity e ≤ 2*src e ∧
      (w.piece.capacity e).size ≤ PathBitSize.capacityBits src+2 := by
  obtain ⟨e,_,_,copies⟩ := FinalOutputBits.copies_le_capacity w
  refine ⟨⟨e,copies.trans (small e)⟩,?_⟩
  intro e
  have pos : 0<w.copies := by
    have h := w.positive
    rw [←FrameSolver.copies_eq,←w.copies_eq] at h
    exact_mod_cast h
  have low := Nat.le_mul_of_pos_left (w.piece.capacity e) pos
  have cap := CapacityDecompositionBits.partial_recombination S {w.index} e
  simp only [Finset.sum_singleton] at cap
  have upper : w.copies*w.piece.capacity e≤2*src e := by
    rw [w.copies_eq,w.piece_eq]
    exact cap.trans (small e)
  exact ⟨low,upper,(size_of_grid_count (by decide : 2≤4) (low.trans upper)).trans
    (Nat.add_le_add_right (edge_bits src e) 2)⟩

private theorem piece_congr (hn : 0<n) (hm : 0<m) (v : GeneratorCore.Piece G l)
    (adm : Admissible G l) (f g : PositiveArity.Large)
    (equal : ∀ x, pieceCall hn hm v adm=some x → x.run f=x.run g) :
    (pieceWith (PositiveArity.unit hn hm f) v adm).answer.val =
      (pieceWith (PositiveArity.unit hn hm g) v adm).answer.val := by
  let F := unitSolver (PositiveArity.unit hn hm f)
  let U := unitSolver (PositiveArity.unit hn hm g)
  by_cases dead : rewardUnits (ReserveCore.tails v.den v.paths)=0
  · exact (physicalUnitPieceWith_closed (by decide : 0<2) F v adm dead).1.trans
      (physicalUnitPieceWith_closed (by decide : 0<2) U v adm dead).1.symm
  · let H := FourGraph G v (unitRows v)
    let d := FourCap G v (unitRows v)
    let normal := (piece_four_spec v adm).1
    have same := dispatch_congr hn hm H d normal f g (equal _ (by simp only [pieceCall,if_neg dead,H,d,normal]))
    have agree : F H d normal=U H d normal := by simp only [F,U,unitSolver,same]
    have lhs := (physicalUnitPieceWith_live (by decide : 0<2) F v adm dead).1
    have rhs := (physicalUnitPieceWith_live (by decide : 0<2) U v adm dead).1
    refine congrArg Subtype.val (lhs.trans (Eq.trans ?_ rhs.symm))
    rw [agree]

private theorem assemble_congr (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S)
    (adm : Admissible G l) (f g : PositiveArity.Large)
    (equal : ∀ x ∈ onCone hn hm r adm, x.run f=x.run g) :
    (assembleWith (PositiveArity.unit hn hm f) r adm).answer.val =
      (assembleWith (PositiveArity.unit hn hm g) r adm).answer.val := by
  rw [FinalOutputBits.assembled_eq,FinalOutputBits.assembled_eq]
  apply congrArg (fun (rows : List (ℕ × Route G × ℕ)) => RawPaths.positiveCounts (rows.map (fun z : ℕ × Route G × ℕ => (z.2.1,z.1*z.2.2))))
  unfold FinalOutputBits.writerInputs
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro w hw
  rw [piece_congr hn hm w.piece adm f g (fun x hit => equal x (List.mem_filterMap.mpr ⟨w,hw,hit⟩))]

open Island.EdgePriceQuery

/-- No unit calls are made after an opening grid hit or an integral tail.
The other tails each contribute their one actual call. -/
def finishCalls (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (cert : {a : Answer G // a.check c=true}) : List RootCall :=
  match (GridReweight.attempt (by decide : 0<2) c cert.val cert.property).value with
  | some _ => []
  | none =>
    let a := initial G cert.val
    let ok := check_initial G c _ cert.property
    let pre := prepareCone c even a ok
    onCone (S:=pre.setup.value) hn hm pre.generators (admissible a ok)

theorem finish_calls_bound (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (cert : {a : Answer G // a.check c=true}) :
    let calls := finishCalls hn hm G c even cert
    calls.length≤G.nE ∧ ∀ x ∈ calls, RootBound G x := by
  unfold finishCalls
  dsimp only
  split
  · simp
  · exact onCone_bound .. 

private theorem finish_congr (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (cert : {a : Answer G // a.check c=true}) (f g : PositiveArity.Large)
    (same : ∀ x ∈ finishCalls hn hm G c even cert, x.run f=x.run g) :
    (RoundedOriginalSolver.finish (PositiveArity.unit hn hm f) G c even cert).val=
      (RoundedOriginalSolver.finish (PositiveArity.unit hn hm g) G c even cert).val := by
  unfold RoundedOriginalSolver.finish
  dsimp only
  split
  · rfl
  · rename_i miss
    simp only [finishCalls,miss] at same
    exact assemble_congr _ _ _ _ _ _ same

def generalCalls (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) : List RootCall :=
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  let even : InnerEuler G d := by dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
  finishCalls hn hm G d even (RoundedOriginalSolver.certificate hn hm d)

/-- The exact release-branch generator interface, expressed solely in the
original input graph and its given capacities. Replacing the backend away
from this list cannot change any of the returned paths or multiplicities. -/
theorem original_generator_roots (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) :
    let calls := generalCalls hn hm G c
    calls.length≤G.nE ∧ (∀ x ∈ calls, RootBound G x) ∧ ∀ f g : PositiveArity.Large,
      (∀ x ∈ calls, x.run f=x.run g) →
      (RoundedOriginalSolver.general hn hm f G c).val=(RoundedOriginalSolver.general hn hm g G c).val := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  let even : InnerEuler G d := by dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
  have bound := finish_calls_bound hn hm G d even (RoundedOriginalSolver.certificate hn hm d)
  exact ⟨bound.1,bound.2,fun f g eq => finish_congr hn hm G d even _ f g eq⟩

open OptimizedPricing OptimizedPricing.RecursiveRoundedPriceBits OptimizedPricing.RecursivePriceScope
open OptimizedPricing.SparseNewton

theorem RootBound.frame {x : RootCall} (h : RootBound G x) :
    Frame (rootSize G) x.graph x.capacity :=
  frame_of_width _ (by have := h.queueWidth; unfold physical; omega) h.edgeCapacity

/-- The four-vertex exceptional padding is included in the original-size
bound for this actual root's measured rounded price report. -/
theorem opening_registers (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (x : RootCall) (visited : x ∈ generalCalls hn hm G c)
    {a q : Multiflow.AlgorithmArithmeticSparse.Vec (dim x.graph)} (call : NewtonCall x.graph x.capacity a q)
    (k : ℕ) (room : k+1≤dim x.graph) :
    let op := Multiflow.AlgorithmArithmeticSparse.Newton.realize (cgRows x.graph a)
    let rhs := (Multiflow.AlgorithmArithmeticSparse.Newton.rhs (cgRows x.graph a) q).value
    let state := Multiflow.AlgorithmArithmeticCG.TraceBits.run op rhs k
    state.rho≠0 → Multiflow.AlgorithmArithmeticCG.TraceBits.StepTrace op state (cgBits (childDimension G+4)) := by
  have bounded := (original_generator_roots hn hm G c).2.1 x visited
  exact cg_registers (by have := bounded.verticesEdges; unfold physical; omega)
    (by have := x.largeRed; omega) (by have := x.largeBlue; omega) x.capacity
    (fun i => (bounded.edgeCapacity i).trans (by omega)) call k room

/-- Before constructing the sparse root, the physical reserve first forms
an LCM product and then splits path units into a quotient and a remainder.
The initial modulus of this very prepared frame supplies the graph bound. -/
theorem prepared_reserve (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (a : CapacityReduction.Fractional G) (ok : a.check c=true)
    (w : WeightedPiece (prepareCone c even a ok).setup.value) :
    let H := G.nE*(1+Nat.clog 2 G.nE)
    (∀ row xs, (row::xs).Sublist (rationalStock w.piece.rays) →
      row.2.den≤2^H ∧ (GeneratorCore.denReport xs).den≤2^H ∧
      row.2.den*(GeneratorCore.denReport xs).den≤2^(H+H)) ∧
    ∀ row ∈ rationalStock w.piece.rays,
      let D := (GeneratorCore.denReport (rationalStock w.piece.rays)).den
      let units := row.2.num.natAbs*(D/row.2.den)
      units≤2^(4*G.nE*H+H+H) ∧ units/D≤2^(4*G.nE*H+H+H) ∧ units%D<2^H ∧
        2*(units/D)≤2*2^(4*G.nE*H+H+H) := by
  let S := (prepareCone c even a ok).setup.value
  have height : S.f.d≤2^(G.nE*(1+Nat.clog 2 G.nE)) := CapacityReduction.frameReport_modulus c even a ok
  exact ⟨CapacityDecompositionBits.reserve_lcm_product S height w,
    CapacityDecompositionBits.reserve_path_units S height w 2⟩

end Multiflow.DoubleClique.GeneratorRootBits
