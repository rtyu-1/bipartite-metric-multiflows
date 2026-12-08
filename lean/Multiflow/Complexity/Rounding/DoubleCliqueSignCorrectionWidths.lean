import Multiflow.Complexity.Rounding.DoubleCliqueRepairRegisterWidths
import Multiflow.Complexity.Rounding.DoubleCliqueKernelCorrectionBits

namespace Multiflow.DoubleClique.SignCorrectionTrace
open Multiflow.AlgorithmArithmeticCG
open private Bounded const add mul pow bits trial cg_trace coefficients from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

/-- The independent-column read uses a table of pivots, a Gram solve of
the chosen rank, and an expansion back to physical columns. -/
def readerWidth (E d r Y : ℕ) :=
  let G := RepairAffineRounding.gramBits E r 0 Y
  SupportTableBits.stepBits E d+G+TraceBits.traceBits r r G+RepairAffineRounding.coefficientBits E r 0 Y

def afterWidth (E d nz B u v : ℕ) :=
  let L := RepairNewtonBits.graphTrialBits E d nz 0 2
  let A := RepairStateBits.snapBits E d 0 L
  let Y := (B+1)*d
  let X := RepairAffineRounding.coefficientBits E u 0 Y
  let P := (X+1)*d
  let R := Y+P+1
  let Z := RepairAffineRounding.coefficientBits E v 0 R
  10*(B+L+A+(L+1)*d+Y+X+P+R+Z+1)+
    readerWidth E d u Y + readerWidth E d v R + readerWidth E d v ((L+1)*d)

private structure Shape where
  rows : ℕ
  cols : ℕ
  cells : ℕ
  input : ℕ
  first : ℕ
  second : ℕ

private def room (i : Shape) := 1+i.rows+i.cols+i.cells+i.input+i.first+i.second

local macro "close_width" : tactic => `(tactic| repeat' first
  | with_reducible assumption | with_reducible apply const | with_reducible apply add (by assumption)
  | with_reducible apply mul | with_reducible apply pow | with_reducible apply bits)

private theorem reader_poly {ι : Type} {s E d r Y : ι → ℕ} (pos : ∀i,0<s i)
    (er : Bounded s E) (cols : Bounded s d) (rank : Bounded s r) (rhs : Bounded s Y) :
    Bounded s (fun i => readerWidth (E i) (d i) (r i) (Y i)) := by
  have gram : Bounded s (fun i => RepairAffineRounding.gramBits (E i) (r i) 0 (Y i)) := by
    unfold RepairAffineRounding.gramBits; close_width
  have solution := cg_trace pos rank rank gram
  have coeff := coefficients pos er rank (const (s:=s) 0) rhs
  have tab : Bounded s (fun i => SupportTableBits.stepBits (E i) (d i)) := by
    unfold SupportTableBits.stepBits SupportTableBits.tableBits CompactRecoveryBits.weightBits; close_width
  exact add pos (add pos (add pos tab gram) solution) coeff

theorem after_polynomial :
    ∃ A k : ℕ, ∀ E d nz B u v, afterWidth E d nz B u v≤A*(1+E+d+nz+B+u+v)^k := by
  have pos (i : Shape) : 0<room i := by unfold room; omega
  have er : Bounded room Shape.rows := ⟨1,1,fun i => by simp [room]; omega⟩
  have cols : Bounded room Shape.cols := ⟨1,1,fun i => by simp [room]; omega⟩
  have nz : Bounded room Shape.cells := ⟨1,1,fun i => by simp [room]; omega⟩
  have inp : Bounded room Shape.input := ⟨1,1,fun i => by simp [room]; omega⟩
  have first : Bounded room Shape.first := ⟨1,1,fun i => by simp [room]; omega⟩
  have second : Bounded room Shape.second := ⟨1,1,fun i => by simp [room]⟩
  let L := fun i : Shape => RepairNewtonBits.graphTrialBits i.rows i.cols i.cells 0 2
  have len : Bounded room L := trial pos er cols nz
  have images : Bounded room (fun i => (L i+1)*i.cols) := by close_width
  have lifted : Bounded room (fun i => (0+L i+1)*i.cols) := by close_width
  have corrected := coefficients pos er cols (const (s:=room) 0) lifted
  have snap : Bounded room (fun i => RepairStateBits.snapBits i.rows i.cols 0 (L i)) := by
    unfold RepairStateBits.snapBits; close_width
  let Y := fun i : Shape => (i.input+1)*i.cols
  have y : Bounded room Y := by dsimp only [Y]; close_width
  let X := fun i => RepairAffineRounding.coefficientBits i.rows i.first 0 (Y i)
  have x : Bounded room X := coefficients pos er first (const (s:=room) 0) y
  let P := fun i => (X i+1)*i.cols
  have p : Bounded room P := by dsimp only [P]; close_width
  let R := fun i => Y i+P i+1
  have r : Bounded room R := by dsimp only [R]; close_width
  have z := coefficients pos er second (const (s:=room) 0) r
  have a := reader_poly pos er cols first y
  have b := reader_poly pos er cols second r
  have c := reader_poly pos er cols second images
  have body : Bounded room (fun i => 10*(i.input+L i+RepairStateBits.snapBits i.rows i.cols 0 (L i)+
      (L i+1)*i.cols+Y i+X i+P i+R i+RepairAffineRounding.coefficientBits i.rows i.second 0 (R i)+1)) := by
    close_width
  obtain ⟨A,k,all⟩ := add pos (add pos (add pos body a) b) c
  exact ⟨A,k,fun E d nz B u v => all ⟨E,d,nz,B,u,v⟩⟩

end Multiflow.DoubleClique.SignCorrectionTrace
