import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityHeight
import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticCone
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG

/-! Store each parity pivot's incidence row, residues, and updated matrix.
A later column encoding carries a stored coordinate vector between pivots. -/
namespace Multiflow.DoubleClique.CapacityRays.CachedParity
open Matrix Finset Algorithm.ArithmeticDivision Algorithm.ArithmeticCone
open AlgorithmArithmeticCG (Work)
open private coeff other divide step ChartFor ChartFor.encode ChartFor.E buildChart row_step
  from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueParityCoordinates
variable {d : ℕ}
abbrev Coordinate (d : ℕ) := Fin d → ℤ
abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

private def readVector (v : Vector ℤ d) : Coordinate d := fun j => v[j]

structure Table (d : ℕ) where
  matrix : Square d
  encode : Coordinate d → Work (Vector ℤ d)

private def offset (u : Vector (Result ℤ) d) (p j : Fin d) : ℤ := if j=p then 1 else u[j].rem

private def advance (u : Vector (Result ℤ) d) (p : Fin d) (y : Work (Vector ℤ d)) : Work (Vector ℤ d) :=
  let z := y.value[p] - ∑ j ∈ univ.erase p, offset u p j * y.value[j]
  let out := signed z 2
  ⟨y.value.set p out.quot,y.ops+out.work+3*d+1⟩

private def divisions (r : Coordinate d) (E : Square d) :=
  Vector.ofFn (fun j => signed ((r ᵥ* E) j) 2)

private def hit (u : Vector (Result ℤ) d) :=
  (List.finRange d).find? (fun j => decide (u[j].rem≠0))

private def next (C : Table d) (u : Vector (Result ℤ) d) (p : Fin d) : Table d :=
  let ds := Vector.ofFn (offset u p)
  let E := squareRead (squareValues (fun i j => C.matrix i j + C.matrix i p * ds[j]))
  ⟨E,fun x => advance u p (C.encode x)⟩

def prepare : List (Coordinate d) → Work (Table d)
  | [] => ⟨⟨1,fun x => ⟨Vector.ofFn x,0⟩⟩,0⟩
  | r::rs =>
    let C := prepare rs
    let u := divisions r C.value.matrix
    let w := C.ops+5*d*d+2*d+∑ j : Fin d,u[j].work
    match hit u with
    | none => ⟨C.value,w⟩
    | some p => ⟨next C.value u p,w+2*d*d⟩

private theorem hit_eq (r : Coordinate d) (E : Square d) :
    hit (divisions r E) = (List.finRange d).find? (fun j => decide (¬(2:ℤ) ∣ (r ᵥ* E) j)) := by
  simp only [hit,divisions,Fin.getElem_fin,Vector.getElem_ofFn,
    (signed_spec _ _).2,Int.dvd_iff_emod_eq_zero]

private theorem offset_eq (r : Coordinate d) (E : Square d) (p j : Fin d) :
    offset (divisions r E) p j = coeff (r ᵥ* E) p j := by simp [offset,divisions,coeff,signed_spec]

private theorem next_matrix (C : Table d) (r : Coordinate d) (p : Fin d) :
    (next C (divisions r C.matrix) p).matrix = C.matrix * step (r ᵥ* C.matrix) p := by
  ext i j
  change _ = (C.matrix i ᵥ* step (r ᵥ* C.matrix) p) j
  simp only [next,squareRead_values,Fin.getElem_fin,Vector.getElem_ofFn,offset_eq,row_step]

private theorem advance_eq (r : Coordinate d) (E : Square d) (p : Fin d) (y : Work (Vector ℤ d)) (j : Fin d) :
    (advance (divisions r E) p y).value[j] = divide (r ᵥ* E) p (fun k => y.value[k]) j := by
  by_cases h : j=p
  · subst j; simp [advance,divide,other,offset_eq,signed_spec]
  · have ne : j.val≠p.val := fun eq => h (Fin.ext eq)
    simp [advance,divide,Function.update_of_ne h,h,ne,Ne.symm ne]

private def rawHit (r : Coordinate d) (rs : List (Coordinate d)) :=
  (List.finRange d).find? fun j => decide (¬(2:ℤ) ∣ (r ᵥ* ChartFor.E (buildChart rs)) j)

private theorem raw_none (r : Coordinate d) (rs : List (Coordinate d)) (h : rawHit r rs=none) :
    ChartFor.E (buildChart (r::rs))=ChartFor.E (buildChart rs) ∧
    ChartFor.encode (buildChart (r::rs))=ChartFor.encode (buildChart rs) := by
  unfold rawHit at h
  constructor <;> (conv_lhs => unfold buildChart) <;> dsimp only <;> split
  all_goals rename_i z
  all_goals rw [h] at z
  all_goals first | rfl | cases z

private theorem raw_some (r : Coordinate d) (rs : List (Coordinate d)) (p : Fin d) (h : rawHit r rs=some p) :
    let E := ChartFor.E (buildChart rs)
    ChartFor.E (buildChart (r::rs))=E*step (r ᵥ* E) p ∧
    ChartFor.encode (buildChart (r::rs))=fun x => divide (r ᵥ* E) p (ChartFor.encode (buildChart rs) x) := by
  unfold rawHit at h
  dsimp only
  constructor <;> (conv_lhs => unfold buildChart) <;> dsimp only <;> split
  all_goals rename_i z
  all_goals rw [h] at z
  all_goals first | rfl | cases z <;> rfl

theorem equivalent (rs : List (Coordinate d)) :
    (prepare rs).value.matrix=ChartFor.E (buildChart rs) ∧
    ∀ (x : Coordinate d) (j : Fin d), ((prepare rs).value.encode x).value[j] = ChartFor.encode (buildChart rs) x j := by
  induction rs with
  | nil => simp [prepare,buildChart]
  | cons r rs ih =>
    let C := (prepare rs).value
    let E := ChartFor.E (buildChart rs)
    have Eeq : C.matrix=E := ih.1
    have key : hit (divisions r C.matrix)=rawHit r rs :=
      (hit_eq r _).trans (congrArg (fun e : Square d => (List.finRange d).find?
        (fun j => decide (¬(2:ℤ) ∣ (r ᵥ* e) j))) ih.1)
    cases selected : rawHit r rs with
    | none =>
      have absent := key.trans selected
      obtain ⟨mat,enc⟩ := raw_none r rs selected
      simpa only [prepare,show hit (divisions r (prepare rs).value.matrix)=none from absent,mat,enc] using ih
    | some p =>
      have picked := key.trans selected
      obtain ⟨mat,enc⟩ := raw_some r rs p selected
      simp only [prepare,show hit (divisions r (prepare rs).value.matrix)=some p from picked,mat,enc]
      constructor
      · exact (next_matrix C r p).trans (by rw [Eeq])
      · intro x j
        change (advance (divisions r C.matrix) p (C.encode x)).value[j] =
          divide (r ᵥ* E) p (ChartFor.encode (buildChart rs) x) j
        rw [advance_eq,Eeq,show (fun k => (C.encode x).value[k])=ChartFor.encode (buildChart rs) x from
          funext fun k => ih.2 x k]

variable {n m : ℕ} (G : Network n m)

def rows := ((List.finRange G.nV).filter fun v => decide (∀ t, v ≠ G.terminal t)).map (incidence G)

private theorem rows_length : (rows G).length ≤ G.nV := by
  rw [rows,List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_finRange

/-- The exact old parity chart is retained as the specification. Its fields
are populated from the measured matrix and vector computations. -/
def chartOf (t : Work (Table G.nE)) (rep : t = prepare (rows G)) : ParityChart G := by
  let q := parityChart G
  have mat : t.value.matrix=q.E := rep ▸ (equivalent (rows G)).1
  have enc (x : Coordinate G.nE) : (fun j : Fin G.nE => (t.value.encode x).value[j])=q.encode x :=
    rep ▸ funext ((equivalent (rows G)).2 x)
  refine ⟨t.value.matrix,fun x => readVector (t.value.encode x).value,?_,?_,?_⟩
  · intro x ok
    change t.value.matrix *ᵥ readVector (t.value.encode x).value = x
    rw [show readVector (t.value.encode x).value = _ from enc x,mat]
    exact q.restore x ok
  · rw [mat]; exact q.nonsingular
  · rw [mat]; exact q.even

def chart : Work (ParityChart G) :=
  let t := prepare (rows G)
  ⟨chartOf G t rfl,t.ops+G.nV*(n+m)⟩

theorem chart_eq : (chart G).value=parityChart G := by
  have h := equivalent (rows G)
  have co : (fun x : Coordinate G.nE => readVector (((prepare (rows G)).value.encode x).value)) =
      (parityChart G).encode := funext fun x => funext (h.2 x)
  have mat : (prepare (rows G)).value.matrix=(parityChart G).E := h.1
  have extChart (a b : ParityChart G) (m : a.E=b.E) (e : a.encode=b.encode) : a=b := by
    cases a; cases b; simp_all
  exact extChart _ _ mat co

end Multiflow.DoubleClique.CapacityRays.CachedParity
