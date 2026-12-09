import Multiflow.Complexity.Rounding.DoubleCliqueRepairComparisonGridBits
import Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

/-! A common envelope for the register bounds of one physical sign phase. -/
namespace Multiflow.DoubleClique.RepairInputRegisters
open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (steps)
open RepairNewtonBits

/-- The arithmetic widths used by the sparse Newton trace and by the
two projected coordinate resets. The last bound includes the running
dot products of the cached projection table. -/
def widths (M r len H k B : ℕ) : List ℕ :=
  let L := systemBits M r len H
  let P := Multiflow.AlgorithmArithmeticCG.TraceBits.searchBits r r L
  let F := scanBits r len H P
  let U := Multiflow.AlgorithmArithmeticCG.TraceBits.solutionBits r r L
  let Z := readoutBits M r len H
  let cell := RepairComparisonGridBits.cellBits M k (Z+B+1)
  let table := CachedRepairProjectionBits.entryBits M r (2*len)
  [H,preparationBits H,scanBits M len H (preparationBits H),(3*L+1)*(r+1),U,
   Multiflow.AlgorithmArithmeticCG.TraceBits.residualBits r r L,
   P,Multiflow.AlgorithmArithmeticCG.TraceBits.normBits r r L,
   Multiflow.AlgorithmArithmeticCG.TraceBits.traceBits r r L,
   F,2*H+F,scanBits M len H (2*H+F),scanBits r len H U,Z,
   B,table,cell,table+cell,(table+cell+1)*M]

open private Bounded const add mul pow mono bits sqrt clog cg_solution cg_trace coefficients phase
  from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths
open Multiflow.AlgorithmArithmeticCG
local macro "close_bound" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible apply const
    | with_reducible apply add (by assumption)
    | with_reducible apply mul
    | with_reducible apply pow
    | with_reducible apply bits
    | with_reducible apply sqrt
    | with_reducible apply clog)

private theorem list_sum {ι : Type} {s : ι → ℕ} (pos : ∀ i,0<s i)
    (fs : List {f : ι → ℕ // Bounded s f}) :
    Bounded s (fun i => (fs.map (fun f => f.val i)).sum) := by
  induction fs with
  | nil => exact const 0
  | cons f rest ih => exact add pos f.property ih

private theorem widths_poly {ι : Type} {s M r len H k B : ι → ℕ} (pos : ∀i,0<s i)
    (hm : Bounded s M) (hr : Bounded s r) (hl : Bounded s len) (hh : Bounded s H)
    (hk : Bounded s k) (hb : Bounded s B) :
    Bounded s (fun i => (widths (M i) (r i) (len i) (H i) (k i) (B i)).sum+1) := by
  let L := fun i => systemBits (M i) (r i) (len i) (H i)
  have prep : Bounded s (fun i => preparationBits (H i)) := by unfold preparationBits; close_bound
  have scan {v a t : ι → ℕ} (hv : Bounded s v) (ha : Bounded s a) (ht : Bounded s t) :
      Bounded s (fun i => scanBits (v i) (len i) (a i) (t i)) := by unfold scanBits; close_bound
  have rhs := scan hm hh prep
  have sys : Bounded s L := by dsimp only [L,systemBits]; close_bound
  have u := cg_solution pos hr hr sys
  have res : Bounded s (fun i => TraceBits.residualBits (r i) (r i) (L i)) := by
    unfold TraceBits.residualBits; close_bound
  have norm : Bounded s (fun i => TraceBits.normBits (r i) (r i) (L i)) := by
    unfold TraceBits.normBits; close_bound
  have p : Bounded s (fun i => TraceBits.searchBits (r i) (r i) (L i)) := by
    unfold TraceBits.searchBits TraceBits.increment; close_bound
  have cg := cg_trace pos hr hr sys
  have f := scan hr hh p
  have scaled : Bounded s (fun i => 2*H i+scanBits (r i) (len i) (H i)
      (TraceBits.searchBits (r i) (r i) (L i))) := by close_bound
  have back := scan hm hh scaled
  have scatter := scan hr hh u
  let Z := fun i => readoutBits (M i) (r i) (len i) (H i)
  have read : Bounded s Z := by dsimp only [Z,readoutBits]; close_bound
  have twice : Bounded s (fun i => 2*len i) := by close_bound
  have entry := coefficients pos hm hr twice (const 0 (s:=s))
  let T := fun i => CachedRepairProjectionBits.entryBits (M i) (r i) (2*len i)
  have table : Bounded s T := by dsimp only [T,CachedRepairProjectionBits.entryBits]; close_bound
  let C := fun i => RepairComparisonGridBits.cellBits (M i) (k i) (Z i+B i+1)
  have cell : Bounded s C := by
    dsimp only [C,RepairComparisonGridBits.cellBits,RepairComparisonGrid.width]
    close_bound
  have initial : Bounded s (fun i => (3*L i+1)*(r i+1)) := by close_bound
  have pair := add pos table cell
  have dense := mul (add pos pair (const 1 (s:=s))) hm
  let entries : List {g : ι → ℕ // Bounded s g} :=
    [⟨_,hh⟩,⟨_,prep⟩,⟨_,rhs⟩,⟨_,initial⟩,⟨_,u⟩,⟨_,res⟩,⟨_,p⟩,⟨_,norm⟩,
     ⟨_,cg⟩,⟨_,f⟩,⟨_,scaled⟩,⟨_,back⟩,⟨_,scatter⟩,⟨_,read⟩,⟨_,hb⟩,⟨_,table⟩,
     ⟨_,cell⟩,⟨_,pair⟩,⟨_,dense⟩]
  exact add pos (list_sum pos entries) (const 1)


/-- The trace budgets before substituting the graph's physical sparsity. -/
def phaseWidths (E d nz : ℕ) : List ℕ :=
  let Q := RepairSchedule.precision E d 2
  let m := RepairTrial.count E d
  let M := symDim m
  let r := d+m
  let len := 2*(3*d+2*nz)+3*m
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let B := signAnchorBits m (2*Q.size)
  let H := phaseInputBits M r len 1 B k (steps M ratio)
  widths M r len H k B

theorem shape_bound :
    ∃ C k : ℕ, ∀ E d nz, (phaseWidths E d nz).sum+1 ≤ C*(2+E+d+nz)^k := by
  let E := fun i : ℕ×ℕ×ℕ => i.1
  let d := fun i : ℕ×ℕ×ℕ => i.2.1
  let nz := fun i : ℕ×ℕ×ℕ => i.2.2
  let s := fun i => 2+E i+d i+nz i
  have pos (i) : 0<s i := by dsimp [s]; omega
  have hE : Bounded s E := ⟨1,1,fun i => by dsimp only [s]; rw [one_mul,pow_one]; omega⟩
  have hd : Bounded s d := ⟨1,1,fun i => by dsimp only [s]; rw [one_mul,pow_one]; omega⟩
  have hz : Bounded s nz := ⟨1,1,fun i => by dsimp only [s]; rw [one_mul,pow_one]; omega⟩
  let m := fun i => RepairTrial.count (E i) (d i)
  let M := fun i => symDim (m i)
  let r := fun i => d i+m i
  let len := fun i => 2*(3*d i+2*nz i)+3*m i
  let Q := fun i => RepairSchedule.precision (E i) (d i) 2
  let ratio := fun i => signRatio (E i) (d i) (Q i)
  let k := fun i => RepairRounding.gridBits (M i) (ratio i)
  let N := fun i => steps (M i) (ratio i)
  have hm : Bounded s m := by dsimp only [m,RepairTrial.count]; close_bound
  have hM : Bounded s M := by dsimp only [M,symDim]; close_bound
  have hr : Bounded s r := by dsimp only [r]; close_bound
  have hl : Bounded s len := by dsimp only [len]; close_bound
  have siz : Bounded s (fun i => RepairSchedule.size (E i) (d i)) := by
    unfold RepairSchedule.size; close_bound
  have log : Bounded s (fun i => RepairSchedule.logarithm (E i) (d i) 2) := by
    unfold RepairSchedule.logarithm; close_bound
  have prec : Bounded s (fun i => (Q i).size) := by
    apply mono _ (fun i => (compact_sign_parameters (E i) (d i) 2).1)
    close_bound
  have mesh : Bounded s k := by
    apply mono _ (fun i => (compact_sign_parameters (E i) (d i) 2).2.1)
    close_bound
  have count : Bounded s N := by
    apply mono _ (fun i => (compact_sign_parameters (E i) (d i) 2).2.2)
    close_bound
  let B := fun i => signAnchorBits (m i) (2*(Q i).size)
  have anchor : Bounded s B := by dsimp only [B,signAnchorBits,RepairAffineRounding.anchorBits]; close_bound
  have H := phase pos hM hr hl (const (s:=s) 1) anchor mesh count
  obtain ⟨A,j,all⟩ := widths_poly pos hM hr hl H mesh anchor
  exact ⟨A,j,fun e t z => all (e,t,z)⟩


end Multiflow.DoubleClique.RepairInputRegisters
