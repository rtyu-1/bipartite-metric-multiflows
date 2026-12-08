import Multiflow.Complexity.Recursion.DoubleCliqueGeneratorPrepWork
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueSwitchReference
import Multiflow.Complexity.Arithmetic.DoubleCliqueReserveTableWork

/-! A single physical run drives generation of the compressed signed
coordinates, the four-regular child solve and both inverse projections. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly Island StockLanes SparseTurns.SwitchGraph AlgorithmArithmeticSparse RawPaths
open private forwardAssembly from Multiflow.Complexity.Recursion.DoubleCliqueSwitchRowsWork
open private livePiece from Multiflow.Algorithm.FlowAssembly.DoubleCliqueSwitchReference
variable {n m k : ℕ} {G : Network n m} {l : Fin G.nE→ℝ}
private abbrev Conserved {H : Network n m} (j : Class n m→Fin H.nE→ℤ) :=
  ∀ c, LineFlow.Conserved H (fun e => (j c e:ℝ))
private abbrev Rows {H : Network n m} {j : Class n m→Fin H.nE→ℤ} (h : Conserved j) :=
  (SparseLaneStock.assemble H j h).rows
private abbrev Four {H : Network n m} (rows : Counts H) :=
  let W := network H (compactRows H rows)
  UnitFour (FourValent.Pad.graph W) (FourValent.Pad.cap W)

private structure Reduction (H : Network n m) where
  rows : Counts H
  scanOps : ℕ
  readOps : ℕ
  finishOps : ℕ
  switchOps : ℕ
  peelOps : ℕ

/-- Every extracted simple support path and its proper terminal prefix have
at most V steps. Allow a full comparison of this prefix for each of E
residual entries, the physical bottleneck scan, and the coordinate
orientation and terminal-owner tables. -/
def peelSetup (H : Network n m) (rows : Counts H) : ℕ :=
  16*(LaneClass.count n m+1)*(H.nV+H.nE+1)*(n+m+1)+
    20*(rows.length+1)*(H.nE+1)*(H.nV+1)

private def onSigned (solver : FourSolver n m k) (H : Network n m) (j : Class n m→Fin H.nE→ℤ)
    (h : Conserved j) : Four (Rows h) → Reduction H := by
  let d := SparseLaneStock.assemble H j h
  let rows := d.rows
  let turns := rowsWithWork H rows
  let frame := SwitchFrame.prepare H turns.value
  let f := frame.value.run (β:=fun H c => UnitFour H c → SharpUnitMethod.Result H c k) H turns.value solver
  intro four
  let child := f four
  let clean := positiveCounts child.answer.val
  let back := recoverRowsWithWork H rows turns.value rfl frame.value.switchSize frame.value.switchSize_eq clean
  exact ⟨back.value,child.scanOps,child.readOps,child.finishOps,d.searchOps+turns.ops+frame.ops+back.ops,
    peelSetup H rows⟩

structure PreparedPiece (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  result : PhysicalSwitchResult G c k
  prepOps : ℕ

private def signedFor (G : Network n m) (den : ℕ) (raw : Counts G) (parity : Fin G.nE→Fin 2) (pos : 0<den) :=
  let slots := slotFlow G den pos raw parity
  compressedFlow_conserved G den raw parity slots (slot_total G den pos raw parity)

private abbrev Family (_k : ℕ) (u : (H : Network n m) × (Class n m→Fin H.nE→ℤ)) :=
  (h : Conserved u.2) → Four (Rows h) → Reduction u.1

private theorem cachedFour (g : GeneratorCore.Piece G l) (adm : Admissible G l) (den : ℕ) (raw : Counts G)
    (de : den=g.den) (pe : raw=g.paths) (pos : 0<den) : Four (Rows (signedFor G den raw g.parity pos)) := by
  subst den;subst raw
  exact (piece_four_spec g adm).1

private structure Imported (G : Network n m) where
  stock : Counts G
  scan : ℕ
  read : ℕ
  original : ℕ
  finish : ℕ
  switch : ℕ
  peeling : ℕ

private def runTable (solver : FourSolver n m k) (G : Network n m) (den : ℕ) (raw : Counts G)
    (p : Fin G.nE→Fin 2) (pos : 0<den) (a : CompressedTables G den raw p pos)
    (four : Four (Rows (signedFor G den raw p pos))) : Imported G :=
  let packed := a.run (β:=Family (n:=n) (m:=m) k) G den raw p pos (onSigned solver) (signedFor G den raw p pos) four
  let read := a.read G den raw p pos (positiveCounts packed.rows)
  ⟨read.1,packed.scanOps,packed.readOps,read.2,packed.finishOps,packed.switchOps,packed.peelOps⟩

set_option maxHeartbeats 1600000 in
private theorem runTable_eq (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) (den : ℕ) (raw : Counts G) (de : den=g.den) (pe : raw=g.paths)
    (pos : 0<den) (a : CompressedTables G den raw g.parity pos) (four : Four (Rows (signedFor G den raw g.parity pos))) :
    let r := runTable solver G den raw g.parity pos a four
    let ref := livePiece hk solver g adm
    (ReserveCore.restore g.den k g.paths r.stock,r.scan,r.read,r.original,r.finish,r.switch,r.peeling)=
      (ref.answer.val,ref.scanOps,ref.readOps,ref.originalReadOps,ref.finishOps,ref.switchOps,peelSetup (ResidualUnit G g) (unitRows g)) := by
  subst den;subst raw
  simp only [runTable,CompressedTables.read_eq,CompressedTables.run_eq,onSigned,livePiece,signedFor,
    unitRowsWithSearchWork,forwardAssembly,unitRows,forwardCounts,forwardRows]

private theorem sameResult {c : Fin G.nE→ℕ} (a b : PhysicalSwitchResult G c k)
    (eq : (a.answer.val,a.scanOps,a.readOps,a.originalReadOps,a.finishOps,a.switchOps)=
      (b.answer.val,b.scanOps,b.readOps,b.originalReadOps,b.finishOps,b.switchOps)) : a=b := by
  cases a;cases b
  simp only [PhysicalSwitchResult.mk.injEq,Subtype.ext_iff]
  simpa only [Prod.mk.injEq] using eq

private def dropPeel (x : Counts G × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1)

private def fromPrepared (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) (input : GeneratorCore.ReserveTable g k) :
    {r : PreparedPiece G g.capacity k // r.result=livePiece hk solver g adm} := by
  let raw := input.rows
  let den := input.den
  have pos : 0<den := by change 0 < input.den;rw [input.den_eq];exact GeneratorCore.commonDen_pos _
  let parity := Vector.ofFn fun e : Fin G.nE =>
    (⟨(g.capacity e-loadUnits input.whole e)%2,Nat.mod_lt _ (by decide)⟩ : Fin 2)
  let bits (e : Fin G.nE) := parity[e.val]
  have same : bits=g.parity := by
    funext e;simp only [bits,parity,Vector.getElem_ofFn,input.whole_eq];rfl
  have tails : input.tails=ReserveCore.tails den raw := by rw [input.tails_eq];simp only [den,raw,input.den_eq,input.rows_eq]
  let ready := prepareCompressedCached G den raw g.parity pos input.tails tails bits same
  have four := cachedFour g adm den raw input.den_eq input.rows_eq pos
  let r := runTable solver G den raw g.parity pos ready.value four
  let native := livePiece hk solver g adm
  have decoded := runTable_eq hk solver g adm den raw input.den_eq input.rows_eq pos ready.value four
  have answer : input.reserved++r.stock=native.answer.val := by
    rw [input.reserved_eq]
    exact congrArg Prod.fst decoded
  let value : PhysicalSwitchResult G g.capacity k :=
    ⟨⟨input.reserved++r.stock,answer.symm ▸ native.answer.property⟩,r.scan,r.read,r.original,r.finish,r.switch⟩
  let setup := 16*(raw.length+1)*(G.nE+1)^2
  refine ⟨⟨value,ready.ops+r.peeling+setup+input.ops⟩,sameResult value native ?_⟩
  simpa only [value,input.reserved_eq,ReserveCore.restore,dropPeel] using congrArg (dropPeel (G:=G)) decoded

private def atInput (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) (input : GeneratorCore.ReserveTable g k) : PreparedPiece G g.capacity k := by
  if closed : input.tailReward=0 then
    have eq : rewardUnits (ReserveCore.tails g.den g.paths)=0 := input.reward_eq.symm.trans closed
    have exactRows := (switchPieceRef_closed hk solver g adm eq).1
    have answer : input.reserved=(switchPieceRef hk solver g adm).answer.val := by
      rw [input.reserved_eq,exactRows,ReserveCore.restore,List.append_nil]
    exact ⟨⟨⟨input.reserved,answer.symm ▸ (switchPieceRef hk solver g adm).answer.property⟩,0,0,0,0,0⟩,input.ops⟩
  else exact (fromPrepared hk solver g adm input).val

def preparedUnitPiece (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) : PreparedPiece G g.capacity k :=
  atInput hk solver g adm (GeneratorCore.reserveTable g k)

set_option maxHeartbeats 1200000 in
private theorem atInput_eq (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) (input : GeneratorCore.ReserveTable g k) :
    (atInput hk solver g adm input).result=switchPieceRef hk solver g adm := by
  by_cases closed : input.tailReward=0
  · have eq := input.reward_eq.symm.trans closed
    simp only [atInput,dif_pos closed,switchPieceRef,dif_pos eq,input.reserved_eq,ReserveCore.restore,List.append_nil]
  · have eq : rewardUnits (ReserveCore.tails g.den g.paths)≠0 := by rwa [←input.reward_eq]
    simp only [atInput,dif_neg closed,switchPieceRef,dif_neg eq]
    exact (fromPrepared hk solver g adm input).property

theorem preparedUnitPiece_eq (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) : (preparedUnitPiece hk solver g adm).result=switchPieceRef hk solver g adm :=
  atInput_eq hk solver g adm _

private theorem peel_bound (g : GeneratorCore.Piece G l) :
    let N := inputSize G
    let A := LaneClass.count n m+1
    peelSetup (ResidualUnit G g) (unitRows g)≤1000*A^3*N^3 := by
  let H := ResidualUnit G g
  let N := inputSize G
  let C := LaneClass.count n m
  let A := C+1
  let B := A*N
  have e : G.nE+1≤N := by dsimp [N,inputSize];omega
  have v : G.nV+1≤N := by dsimp [N,inputSize];omega
  have nb : N≤B := Nat.le_mul_of_pos_left _ (by dsimp [A];omega)
  have ab : A≤B := Nat.le_mul_of_pos_right _ (by omega)
  have h := piece_compressed_size G g
  change H.nV=G.nV ∧ H.nE≤(4*C+2)*G.nE at h
  have he : H.nE+1≤4*B := by
    have z := Nat.mul_le_mul_left (4*C+2) e
    dsimp [B,A];nlinarith only [z,h.2]
  have floors : 1≤N := by omega
  have width := unitRows_size g
  change (unitRows g).length≤C*H.nE at width
  have rows : (unitRows g).length+1≤4*A*B := by
    have z := Nat.mul_le_mul_left C he
    have one : 1≤B := by omega
    dsimp [A];nlinarith only [width,z,one]
  have terminals := OptimizedPricing.SparseNewton.QueryBudget.terminal_count G
  have init := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ab) (by omega : H.nV+H.nE+1≤5*B)
  have init' := Nat.mul_le_mul init (by omega : n+m+1≤B)
  have reads := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20 rows) he) (by omega : H.nV+1≤N)
  change 16*A*(H.nV+H.nE+1)*(n+m+1)+20*((unitRows g).length+1)*(H.nE+1)*(H.nV+1)≤1000*A^3*N^3
  dsimp only [B] at init' reads
  nlinarith only [init',reads,Nat.zero_le (A^3*N^3)]

private theorem cached_cost (g : GeneratorCore.Piece G l) (adm : Admissible G l) (den : ℕ) (raw : Counts G)
    (de : den=g.den) (pe : raw=g.paths) (pos : 0<den) (tail : Counts G) (te : tail=ReserveCore.tails den raw)
    (bits : Fin G.nE→Fin 2) (same : bits=g.parity) :
    (prepareCompressedCached G den raw g.parity pos tail te bits same).ops ≤
      2048*(LaneClass.count n m+1)^3*(inputSize G)^3 := by
  subst den;subst raw;subst tail
  exact prepareCompressed_work G g adm bits same

private theorem peeling_cost (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) (den : ℕ) (raw : Counts G) (de : den=g.den) (pe : raw=g.paths)
    (pos : 0<den) (a : CompressedTables G den raw g.parity pos) (four : Four (Rows (signedFor G den raw g.parity pos))) :
    (runTable solver G den raw g.parity pos a four).peeling≤1000*(LaneClass.count n m+1)^3*(inputSize G)^3 := by
  have h := runTable_eq hk solver g adm den raw de pe pos a four
  have eq := congrArg (fun x => x.2.2.2.2.2.2) h
  exact eq.le.trans (peel_bound g)

/-- Decompose the work of one physical run by the sparse signed flow and
the arithmetic height of its retained generator denominator. -/
theorem preparedUnitPiece_work (hk : 0<k) (solver : FourSolver n m k) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) (h : ℕ) (height : g.den≤2^h) :
    let N := inputSize G
    let A := LaneClass.count n m+1
    (preparedUnitPiece hk solver g adm).prepOps≤4096*A^3*N^3+(G.nE+1)*(40+6*h) := by
  let inp := GeneratorCore.reserveTable g k
  let N := inputSize G
  let A := LaneClass.count n m+1
  have den := GeneratorCore.reserveTable_work g k h height
  change inp.ops≤_ at den
  change (atInput hk solver g adm inp).prepOps≤_
  by_cases z : inp.tailReward=0
  · simp only [atInput,dif_pos z];omega
  · simp only [atInput,dif_neg z,fromPrepared]
    have num : inp.rows.length≤G.nE := by
      rw [inp.rows_eq];simpa [GeneratorCore.Piece.paths,GeneratorCore.counts] using
        (CapacityRays.stock_count g.rays).trans g.sparse
    have e : G.nE+1≤N := by dsimp [N,inputSize];omega
    have copy := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega : inp.rows.length+1≤N)) (Nat.pow_le_pow_left e 2)
    have factor : 1≤A^3 := Nat.one_le_pow _ _ (by dsimp [A];omega)
    have large : N^3≤A^3*N^3 := Nat.le_mul_of_pos_left _ factor
    apply Nat.add_le_add _ den
    apply (Nat.add_le_add (Nat.add_le_add (cached_cost g adm _ _ inp.den_eq inp.rows_eq _ _ _ _ _)
      (peeling_cost hk solver g adm _ _ inp.den_eq inp.rows_eq _ _ _)) copy).trans
    change 2048*A^3*N^3+1000*A^3*N^3+16*N*N^2≤4096*A^3*N^3
    nlinarith only [large,Nat.zero_le (A^3*N^3)]

def prepCoefficient := 4200*343

theorem prep_cone_bound {q : ℕ} {c : Fin G.nE→ℕ} {S : CapacityRays.Start G c l q}
    (hk : 0<k) (solver : FourSolver n m k) (r : CapacityRays.ConeRun S) (adm : Admissible G l)
    (height : S.f.d≤2^(G.nE*(1+Nat.clog 2 G.nE))) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (r.pieces.map fun w => (preparedUnitPiece hk solver w.piece adm).prepOps).sum≤prepCoefficient*N^4*L^3 := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let A := LaneClass.count n m+1
  let h := G.nE*(1+Nat.clog 2 G.nE)
  let B := 4200*A^3*N^3
  have e : G.nE+1≤N := by dsimp [N,inputSize];omega
  have np : 1≤N := by omega
  have lp : 1≤L := by dsimp [L];omega
  have logs : N.log2+1≤L := by rw [Nat.log2_eq_log_two];dsimp [L];have := Nat.log_le_clog 2 N;omega
  have count : A≤7*L := by
    have h := classCount_le_log (G:=G)
    change LaneClass.count n m≤6*(N.log2+1) at h
    dsimp [A];omega
  have hN : h≤N*N := by
    apply Nat.mul_le_mul (by omega)
    have step : ∀ b : ℕ, b≤2^b := by
      intro b;induction b with
      | zero => simp
      | succ b ih => rw [pow_succ];have := Nat.one_le_two_pow (n:=b);omega
    have := (Nat.le_pow_iff_clog_le (by decide : 1<2)).1 (step G.nE)
    omega
  have per (w : CapacityRays.WeightedPiece S) :
      (preparedUnitPiece hk solver w.piece adm).prepOps≤B := by
    have bound : w.piece.den≤2^h := by
      rw [w.piece_eq]
      exact (Nat.le_of_dvd S.f.positive (S.generator_den_dvd w.index w.positive)).trans height
    apply (preparedUnitPiece_work hk solver w.piece adm h bound).trans
    have fee := Nat.mul_le_mul e (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hN) 40)
    have N3 : N≤N^3 := Nat.le_self_pow (by decide) _
    have m : N^3≤A^3*N^3 := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by dsimp [A];omega))
    change 4096*A^3*N^3+_≤B
    dsimp [B];nlinarith only [fee,N3,m,Nat.zero_le (A^3*N^3)]
  have fold (xs : List (CapacityRays.WeightedPiece S)) :
      (xs.map fun w => (preparedUnitPiece hk solver w.piece adm).prepOps).sum≤xs.length*B := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (per a) ih).trans_eq (Nat.add_comm ..)
  have len : r.pieces.length≤N := (r.size S).trans (by omega)
  have f := Nat.mul_le_mul len (Nat.mul_le_mul_right (N^3) (Nat.mul_le_mul_left 4200 (Nat.pow_le_pow_left count 3)))
  exact (fold r.pieces).trans (f.trans_eq (by unfold prepCoefficient;ring))

end Multiflow.DoubleClique.GeneratorChannels
