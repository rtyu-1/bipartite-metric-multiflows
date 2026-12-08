import Multiflow.Complexity.Recursion.DoubleCliqueSharedTableWork
import Multiflow.Complexity.Recursion.DoubleCliqueSwitchRowsWork
import Multiflow.Complexity.Registers.DoubleCliquePhysicalPieceRead

/-! Construct the generator's compressed instance from physical tables.
One allocation order serves the indexed graph, signed coordinates and
original-edge expansion table used by the final read. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly StockLanes SparseTurns
open AlgorithmArithmeticSparse (Work)
open private addCells input_lanes_le from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
open private slot from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels
open private siteIndex first from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorShortcuts
open private Allocation allocations allocation coefficient alloc_size endpoints alloc_ends
  from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedForward
open private original chain from Multiflow.Complexity.Recursion.DoubleCliqueShortcutCapacity
open private readBatch from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G) (p : Fin G.nE→Fin 2) (pos : 0<D)
private abbrev Ref := compressed G D ps p
private abbrev Flow := compressedFlow G D ps p (slotFlow G D pos ps p)

structure CompressedTables where
  size : ℕ
  size_eq : size=(Ref G D ps p).nE
  endpoints : Vector (Fin G.nV×Fin G.nV) size
  edge_eq (f : Fin size) : endpoints[f.val]=(Ref G D ps p).edge (f.cast size_eq)
  signed : Class n m → Fin size → ℤ
  signed_eq (c : Class n m) (f : Fin size) : signed c f=Flow G D ps p pos c (f.cast size_eq)
  oldEdges : Array (Expansion G)
  oldEdges_eq : oldEdges=(expansions G D ps p).toArray

/-- The class of a full shortcut is its initial site's class and needs
no second traversal or rank lookup. -/
private theorem seedClass (r : Shortcut G D ps) :
    ((siteIndex G).symm r.start.1).2=shortcutClass G D ps r := by
  have h : outgoing G (first G D ps r.start).1=(siteIndex G).symm r.start.1 := FullLanePairing.atRank_site ..
  exact (congrArg Prod.snd h).symm

def prepareCompressedCached (tail : Counts G) (tailEq : tail=ReserveCore.tails D ps) (bits : Fin G.nE→Fin 2) (bitsEq : bits=p) : Work (CompressedTables G D ps p pos) := by
  let cells := addCells G (lanes G tail)
  let num (a : Axis G) := cells.1[(slot G a).val]
  have numEq : num=numerator G (ReserveCore.tails D ps) := by rw [←tailEq];rfl
  let s := sharedTable G D ps p pos num numEq bits bitsEq
  let t := traceTable G D ps num numEq
  let all : List (Allocation G D ps p) := s.value.slots.map Sum.inl ++ t.value.kept.map Sum.inr
  have allEq : all=allocations G D ps p := by
    simp only [all,s.value.slots_eq,t.value.kept_eq,List.map_ofFn,allocations,Function.comp_def]
  let a := all.toArray
  let size := a.size
  have shape : size=(Ref G D ps p).nE := by simp only [size,a,List.size_toArray,allEq,alloc_size]
  let pick (f : Fin size) := a[f.val]
  have pickEq (f : Fin size) : pick f=allocation G D ps p (f.cast shape) := by
    simp only [pick,a,List.getElem_toArray,allocation,List.get_eq_getElem]
    simp only [Fin.coe_cast,allEq]
  let es := Vector.ofFn fun f => endpoints G D ps p (pick f)
  let work (c : Class n m) (f : Fin size) :=
    match pick f with
    | .inl v => s.value.flow G D ps p v c
    | .inr r => if ((siteIndex G).symm r.start.1).2=c then (D:ℤ) else 0
  have workEq (c : Class n m) (f : Fin size) : work c f=Flow G D ps p pos c (f.cast shape) := by
    unfold Flow compressedFlow
    rw [←pickEq]
    cases z : pick f with
    | inl v => simp only [work,z,coefficient,Sum.elim_inl,s.value.flow_eq]
    | inr r => simp only [work,z,coefficient,Sum.elim_inr,seedClass]
  let old := ((s.value.slots.map fun r => original G r.1) ++ t.value.kept.map (chain G D ps)).toArray
  have oldEq : old=(expansions G D ps p).toArray := by
    simp only [old,s.value.slots_eq,t.value.kept_eq,expansions,sharedParents,List.map_ofFn,Function.comp_def]
  let data : CompressedTables G D ps p pos := ⟨size,shape,es,fun f => by
    rw [Vector.getElem_ofFn,pickEq,alloc_ends],work,workEq,old,oldEq⟩
  let C := LaneClass.count n m
  let workRows := 16*(C+1)*(ps.length+1)+16*cells.2+16*(C+1)*(G.nE+1)
  let build := 32*(data.size+1)+24*(t.value.visits+1)
  let signedReads := 32*(C+1)^2*(data.size+1)
  exact ⟨data,s.ops+t.ops+workRows+build+signedReads⟩

def prepareCompressed (bits : Fin G.nE→Fin 2) (bitsEq : bits=p) : Work (CompressedTables G D ps p pos) :=
  prepareCompressedCached G D ps p pos (ReserveCore.tails D ps) rfl bits bitsEq

theorem prepareCompressedCached_eq (tail : Counts G) (tailEq : tail=ReserveCore.tails D ps)
    (bits : Fin G.nE→Fin 2) (bitsEq : bits=p) :
    prepareCompressedCached G D ps p pos tail tailEq bits bitsEq=prepareCompressed G D ps p pos bits bitsEq := by
  subst tail;rfl

/-- Includes the shared-slot packing, all full-lane walks, stable allocation
IDs, signed-coordinate table reads and original expansion materialization. -/
theorem prepareCompressed_work {l : Fin G.nE→ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    (bits : Fin G.nE→Fin 2) (bitsEq : bits=g.parity) :
    let C := LaneClass.count n m
    let N := inputSize G
    (prepareCompressed G g.den g.paths g.parity (GeneratorCore.commonDen_pos _) bits bitsEq).ops ≤
      2048*(C+1)^3*N^3 := by
  let N := inputSize G
  let C := LaneClass.count n m
  let A := C+1
  let D := g.den
  let ps := g.paths
  let p := g.parity
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  let tail := ReserveCore.tails D ps
  let cells := addCells G (lanes G tail)
  let num (a : Axis G) := cells.1[(slot G a).val]
  let s := sharedTable G D ps p pos num rfl bits bitsEq
  let t := traceTable G D ps num rfl
  let a := (prepareCompressed G D ps p pos bits bitsEq).value
  have E : G.nE+1≤N := by dsimp [N,inputSize];omega
  have large : 1≤N := by omega
  have largeA : 1≤A := by dsimp [A];omega
  have psSize : ps.length≤G.nE := by simpa [ps,GeneratorCore.Piece.paths,GeneratorCore.counts] using
    (CapacityRays.stock_count g.rays).trans g.sparse
  have S := sharedTable_work G D ps p pos num rfl bits bitsEq
  have T := traceTable_work G g adm num rfl
  change t.ops≤800*A^2*N^3 at T
  change s.ops≤128*A*(G.nE+1)^2 at S
  have size := a.size_eq.le.trans (piece_compressed_size G g).2
  change a.size≤(4*C+2)*G.nE at size
  have queries := t.value.visits_eq.le.trans (piece_shortcut_calls G g adm)
  have adds : cells.2≤ps.length*G.nE := by
    rw [show cells.2=(lanes G tail).length from coalesce_additions ..]
    simpa only [tail,ReserveCore.tails,List.length_map] using input_lanes_le G tail
  have aSize : a.size+1≤4*A*N := by
    have h := Nat.mul_le_mul_left (4*C+2) E
    dsimp [A];nlinarith only [h,size,large]
  have reads : t.value.visits+1≤2*N^2 := by
    have h := Nat.mul_le_mul (by omega : G.nE≤N) E
    nlinarith only [h,queries,Nat.one_le_pow 2 N large]
  let B := A*N
  have NB : N≤B := Nat.le_mul_of_pos_left _ largeA
  have AB : A≤B := Nat.le_mul_of_pos_right _ large
  have B2 : B^2≤B^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have B1 : B≤B^2 := Nat.le_self_pow (by decide) _
  have A2 : A^2≤A^3 := Nat.pow_le_pow_right largeA (by decide)
  have Tcap : t.ops≤800*B^3 := by apply T.trans;dsimp [B];rw [Nat.mul_pow];nlinarith only [Nat.mul_le_mul_right (N^3) A2]
  have Scap := S.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 AB) (Nat.pow_le_pow_left (E.trans NB) 2))
  have ra := Nat.mul_le_mul (Nat.mul_le_mul_left 16 AB) (by omega : ps.length+1≤B)
  have ad := adds.trans (Nat.mul_le_mul (by omega : ps.length≤B) (by omega : G.nE≤B))
  have rb := Nat.mul_le_mul (Nat.mul_le_mul_left 16 AB) (E.trans NB)
  have ga := Nat.mul_le_mul_left 32 aSize
  have gb := Nat.mul_le_mul_left 24 (reads.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left NB 2)))
  have wa := Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left AB 2)) aSize
  change s.ops+t.ops+(16*A*(ps.length+1)+16*cells.2+16*A*(G.nE+1))+
    (32*(a.size+1)+24*(t.value.visits+1))+32*A^2*(a.size+1)≤_
  have ce : (2048*A^3*N^3)=2048*B^3 := by dsimp [B];ring
  rw [ce]
  have ac : 4*A*N=4*B := by dsimp [B];ring
  rw [ac] at ga wa
  nlinarith only [Tcap,Scap,ra,Nat.mul_le_mul_left 16 ad,rb,ga,gb,wa,B1,B2,Nat.zero_le (B^3)]

namespace CompressedTables
variable (a : CompressedTables G D ps p pos)
def graph : Network n m := ⟨G.nV,a.size,fun f => a.endpoints[f.val],G.terminal,G.terminal_injective⟩

private abbrev System (n m : ℕ) := (H : Network n m) × (Class n m→Fin H.nE→ℤ)

private theorem system_eq :
    (⟨a.graph G D ps p pos,a.signed⟩ : System n m)=⟨Ref G D ps p,Flow G D ps p pos⟩ := by
  obtain ⟨size,shape,ends,eEq,j,jEq,_,_⟩ := a
  subst size
  change (⟨⟨G.nV,_,fun f => ends[f.val],G.terminal,G.terminal_injective⟩,j⟩ : System n m)=_
  have e : (fun f : Fin (Ref G D ps p).nE => ends[f.val])=(Ref G D ps p).edge := funext eEq
  rw [e]
  have h : j=Flow G D ps p pos := funext fun c => funext (jEq c)
  rw [h];rfl

/-- All downstream computations receive a graph with a cached physical edge
count and array-valued endpoints. Their dependent output uses its original
physical identifiers through proof erasure. -/
def run {β : System n m → Type*} (solver : ∀ (H : Network n m) (j : Class n m→Fin H.nE→ℤ), β ⟨H,j⟩) :
    β ⟨Ref G D ps p,Flow G D ps p pos⟩ :=
  a.system_eq G D ps p pos ▸ solver (a.graph G D ps p pos) a.signed

theorem run_eq {β : System n m → Type*} (solver : ∀ (H : Network n m) (j : Class n m→Fin H.nE→ℤ), β ⟨H,j⟩) :
    a.run G D ps p pos solver=solver (Ref G D ps p) (Flow G D ps p pos) := by
  let f := fun w : System n m => solver w.1 w.2
  apply (show ∀ x y : System n m, ∀ h : x=y, h ▸ f x=f y from by intro x y h;cases h;rfl)

def read (rows : Counts (Ref G D ps p)) : Counts G × ℕ :=
  let roots := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  let batch := readBatch G D ps p a.oldEdges a.oldEdges_eq roots.value rfl rows
  (batch.1,roots.ops+batch.2)

theorem read_eq (rows : Counts (Ref G D ps p)) : a.read G D ps p pos rows=readCompressedWithWork G D ps p rows := by
  simp only [read,readCompressedWithWork,a.oldEdges_eq]

end CompressedTables
end Multiflow.DoubleClique.GeneratorChannels
