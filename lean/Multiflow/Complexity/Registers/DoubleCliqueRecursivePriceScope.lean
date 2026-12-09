import Multiflow.Complexity.Registers.DoubleCliqueRecursiveRoundedPriceBits
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseGeneratorDimension
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquareWork
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder

/-! A weighted generator first constructs a unit graph from one admissible
piece. The bridge recursion can replace that graph many times. The bridge
score bounds each new frame separately. Within a frame the fork potential
also counts inactive edge identifiers, so even unsuccessful trial graphs
fit in the same physical space. -/
namespace Multiflow.DoubleClique.OptimizedPricing.RecursivePriceScope

open Multiflow.AlgorithmArithmeticSparse Island GeneratorChannels
open SparseNewton SparseNewton.Barrier RecursiveRoundedPriceBits
open private size_fits from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases
open private sizes from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
open private slots_fit from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget
open private option_size from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquareWork
open private size_bounds from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

variable {n m a b p q : ℕ} {G : Network n m}

def physical (G : Network n m) := 1+G.nV+G.nE

/-- The two inequalities passed through the mixed recursion. The numerical
parameter is the size of the initial unit generator graph. -/
structure Frame (N : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) : Prop where
  room : 1+G.nV+11*G.nE ≤ 60*N
  rank : BridgeMassOrder.score G c ≤ 3*N

theorem root_frame (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀i,c i≤1) :
    Frame (inputSize G) G c := by
  have total : ∑i,c i ≤ G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => unit i)).trans_eq (by simp)
  have ordinary := ForkTagPotential.mass_le G c
  rw [ForkTagPotential.mass_eq] at ordinary
  constructor
  · unfold inputSize; omega
  · unfold BridgeMassOrder.score inputSize; omega

set_option maxHeartbeats 1400000 in
theorem piece_frame {l : Fin G.nE→ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let J := FourGraph G g (unitRows g)
    Frame (childDimension G) J (FourCap G g (unitRows g)) := by
  let J := FourGraph G g (unitRows g)
  let d := FourCap G g (unitRows g)
  have u : ∀i,d i≤1 := (piece_four_spec g adm).1.1
  have init := root_frame J d u
  have size := piece_child_dimension g adm
  exact ⟨init.room.trans (Nat.mul_le_mul_left _ size),init.rank.trans (Nat.mul_le_mul_left _ size)⟩

theorem frame_of_width {N : ℕ} (c : Fin G.nE→ℕ) (width : physical G≤N)
    (unit : ∀i,c i≤1) : Frame N G c := by
  have total : ∑i,c i≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => unit i)).trans_eq (by simp)
  have ordinary := ForkTagPotential.mass_le G c
  rw [ForkTagPotential.mass_eq] at ordinary
  unfold physical at width
  exact ⟨by omega,by unfold BridgeMassOrder.score; omega⟩

/-- The child solver receives these three inequalities after edge and
terminal compaction. They remain sufficient after arbitrarily many
recursive bridge splits. -/
theorem bridge_frame {N : ℕ} {c : Fin G.nE→ℕ} (parent : Frame N G c)
    {J : Network a b} (z : Fin J.nE→ℕ) {rank : ℕ}
    (smaller : rank < BridgeMassOrder.score G c) (actual : BridgeMassOrder.score J z=rank)
    (room : 1+J.nV+11*J.nE ≤ 20*(rank+1)) : Frame N J z := by
  have old := parent.rank
  exact ⟨by omega,by omega⟩

theorem warm_room {N : ℕ} {c : Fin G.nE→ℕ} (frame : Frame N G c) {J : Network n m}
    {z : Fin J.nE→ℕ} (ceiling : ForkTagPotential.size J z≤1+G.nV+11*G.nE) :
    physical J≤60*N := by
  apply le_trans _ (ceiling.trans frame.room)
  unfold physical ForkTagPotential.size ForkPhaseSchedule.size
  omega

theorem fork_room {N : ℕ} {c : Fin G.nE→ℕ} (frame : Frame N G c) {J H : Network n m}
    {z : Fin J.nE→ℕ} {d : Fin H.nE→ℕ} (ceiling : ForkTagPotential.size J z≤1+G.nV+11*G.nE)
    (trial : ForkPhaseWork.Within J.nV (J.nE+∑j,z j) H d) :
    physical H≤60*N := (size_fits (c:=z) trial).trans (ceiling.trans frame.room)

/-- Every ordinary vertex of a frozen input has degree four. Terminals
and the two endpoints of each physical edge therefore cover its vertices. -/
theorem frozen_vertices {J : Network n m} {d : Fin J.nE→ℕ} {base : ℕ}
    (data : LiveCore.FrozenInput J d base) : J.nV≤n+m+2*J.nE := by
  classical
  let cell : Terminal n m ⊕ (Fin J.nE × Bool) → Fin J.nV :=
    Sum.elim J.terminal (fun z => if z.2 then (J.edge z.1).1 else (J.edge z.1).2)
  have hit : Function.Surjective cell := by
    intro v
    by_cases pinned : ∃t,J.terminal t=v
    · obtain ⟨t,h⟩ := pinned; exact ⟨.inl t,h⟩
    · have ordinary : CutParity.Ordinary J v := fun t h => pinned ⟨t,h.symm⟩
      have four := data.normal.2 v ordinary
      have arm : ∃e,(J.edge e).1=v ∨ (J.edge e).2=v := by
        by_contra! no
        have zero : degree J d v=0 := by
          unfold degree
          apply Finset.sum_eq_zero
          intro e _
          simp [(no e).1,(no e).2]
        omega
      obtain ⟨e,h|h⟩ := arm
      · exact ⟨.inr (e,true),h⟩
      · exact ⟨.inr (e,false),h⟩
  simpa [Terminal,Nat.mul_comm] using Fintype.card_le_of_surjective cell hit

/-- The exact hypotheses of the connected-leaf callback suffice, even if
the ordinary-component splitter changed every internal graph identifier. -/
theorem connected_room {N : ℕ} {c : Fin G.nE→ℕ} (frame : Frame N G c) (unit : ∀j,c j≤1)
    {J : Network n m} {d : Fin J.nE→ℕ} {base : ℕ} (data : LiveCore.FrozenInput J d base)
    (cheaper : BridgeMassOrder.score J d≤BridgeMassOrder.score G c) : physical J≤60*N := by
  have rank := BridgeTreeCredit.score_le_edges c unit
  have edges : J.nE≤BridgeMassOrder.score J d := by
    change J.nE≤2*ordinaryMass J d+∑i,d i
    have total : (∑ i,d i)=J.nE := by simp [data.one]
    rw [total]
    omega
  have verts := frozen_vertices data
  have terms := QueryBudget.terminal_count G
  have room := frame.room
  unfold physical
  omega

theorem compact_room {c : Fin G.nE→ℕ} (T : LiveCore.View G c) :
    physical T.graph≤physical G := by
  obtain ⟨hv,he⟩ := sizes T
  unfold physical; omega

theorem corner_room (e : Fin G.nE) (red : Bool→Fin n) (blue : Bool→Fin m) :
    physical (tagNetwork e red blue)=physical G+4 := by
  change 1+G.nV+(G.nE+4)=_; unfold physical; omega

theorem anchor_room (s : AnchorQuery.Anchor G) :
    physical (AnchorQuery.network G [s])=physical G+1 := by
  change 1+G.nV+(G.nE+1)=_; unfold physical; omega

theorem gate_room (v : Fin G.nV) (t : Terminal n m) :
    physical (GateQuery.contract G v t)=physical G := rfl

theorem active_room (i j : ℕ) : physical (ActiveTerminals.prepare G i j).value.graph ≤
    1+3*G.nE+i+j := by
  have h := ActiveTerminals.size_bound G i j
  change 1+(ActiveTerminals.prepare G i j).value.size+G.nE≤_
  omega

theorem frozen_room {B : Frozen.Instance n m} {U : CutParity.Component B.G B.c}
    {fallback : Terminal n m} (hn : 2≤n) (hm : 2≤m) (P : Frozen.PhysicalBlock B U fallback) :
    physical P.graph ≤ 1200*physical B.G := (slots_fit hn hm P).2

theorem pool_room (tag : Terminal n m→Terminal a b) :
    physical (Pooling.network G tag)=physical G+a+b := by
  simp [physical,Pooling.network,Terminal]; omega

theorem copies_room (d : Fin G.nE→ℕ) {k : ℕ} (bound : ∀i,d i≤k) :
    physical (UnitCopyRead.graph G d)≤1+G.nV+k*G.nE := by
  have h := UnitCopyRead.edge_count_le G d bound
  rw [Nat.mul_comm] at h
  change 1+G.nV+(UnitCopyRead.graph G d).nE≤_
  omega

/-- A square solver encountering a large ordinary degree runs the switch
construction only once. Its edge count includes all padding IDs. -/
theorem square_room (c : Fin G.nE→ℕ) (eu : InnerEuler G c) (unit : ∀i,c i≤1) :
    physical (BoundedReduction.child c eu)≤32*(physical G)^2 := by
  have h := BoundedReduction.child_size c eu
  have total : ∑i,c i≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => unit i)).trans_eq (by simp)
  have sq := Nat.pow_le_pow_left total 2
  unfold physical
  nlinarith only [h,total,sq,Nat.zero_le (G.nV^2),Nat.zero_le (G.nV*G.nE)]

section Roads
open TwoSide.SmallPartDriver
variable {r : ℕ} {Q : Network 2 r}

/-- All alternatives tested while eliminating road vertices, including
the unsuccessful ones. A change of two candidate edges is paid by
removing one remaining vertex from the list. -/
inductive RoadState (Q : Network 2 r) (c : Fin Q.nE→ℕ) :
    List (Fin Q.nV) → List (Road Q) → Prop where
  | start : RoadState Q c (List.finRange Q.nV) (initial Q c)
  | skip {v vs rows} : RoadState Q c (v::vs) rows → RoadState Q c vs rows
  | candidate {v vs rows child} (o : Ordinary Q v) :
    RoadState Q c (v::vs) rows → child ∈ options rows v o → RoadState Q c vs child

theorem road_room {c : Fin Q.nE→ℕ} {vs rows} (s : RoadState Q c vs rows) :
    physical (MidpointSquareWork.indexedTopology Q rows)≤3*physical Q := by
  have h : rows.length+2*vs.length≤Q.nE+2*Q.nV := by
    induction s with
    | start =>
      have le : (initial Q c).length≤Q.nE := by
        unfold initial
        exact (List.length_filterMap_le ..).trans_eq List.length_finRange
      simp only [List.length_finRange]
      omega
    | skip _ ih => simp only [List.length_cons] at ih; omega
    | candidate o _ mem ih =>
      have le := option_size _ _ o mem
      simp only [List.length_cons] at ih; omega
  change 1+Q.nV+rows.length≤3*(1+Q.nV+Q.nE)
  omega
end Roads

/-- The encoded state upper bound is an explicit polynomial in the
physical space available to the local pricing graph. -/
def lifted (S : ℕ) := (S+4)*S

def stateBits (S : ℕ) := 400000*lifted S*(1+lifted S)^2

theorem lift_le {S : ℕ} (space : physical G≤S) : QueryBudget.graphSize G≤lifted S := by
  have terms := QueryBudget.terminal_count G
  have a := Nat.log2_le_self n
  have b := Nat.log2_le_self m
  unfold QueryBudget.graphSize lifted
  apply Nat.mul_le_mul _ space
  unfold k physical at *
  omega

theorem state_le {S : ℕ} (space : physical G≤S) : graphBits G≤stateBits S := by
  have le := lift_le space
  have cg : Nat.clog 2 (QueryBudget.graphSize G) ≤ lifted S :=
    ((Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (Nat.lt_two_pow_self (n:=QueryBudget.graphSize G)).le).trans le
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ le) (Nat.pow_le_pow_left (Nat.add_le_add_left cg 1) 2)

/-- The stored states, graph dimension and number of sparse rows are
bounded by the original physical size alone. The trace is for the
actual measured rounded report, at each step of both phases. -/
theorem query {S : ℕ} (space : physical G≤S) (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (cap : ∀i,c i≤4*G.nE+1) :
    ReportTrace G hn hm c ∧ graphBits G≤stateBits S ∧
      dim G≤lifted S ∧ (rows G).length≤4*lifted S := by
  obtain ⟨_,d,e⟩ := size_bounds G
  exact ⟨small_query G hn hm c cap,state_le space,d.trans (lift_le space),e.trans (Nat.mul_le_mul_left _ (lift_le space))⟩

end Multiflow.DoubleClique.OptimizedPricing.RecursivePriceScope
