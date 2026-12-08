import Multiflow.Complexity.Registers.DoubleCliquePathBitSize
import Multiflow.Algorithm.Recursion.DoubleCliquePositiveArity

/-! Bit bounds for the original-path writer. The integer multiplication in
`WeightedOutput.scale` takes place before zero-count records are discarded.
All retained cone columns, including those carrying only slack, have a
positive physical capacity entry. The column's integer multiplicity is
therefore itself bounded by an actual input capacity. -/
namespace Multiflow.DoubleClique.FinalOutputBits

open GeneratorAssembly CapacityRays ClassifiedOriginal SparseCapacityReduction
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open Multiflow.Algorithm.ArithmeticCone
open private pieceWith assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private uses_some_edge loadUnits_le row_le_loadUnits size_of_grid_count from Multiflow.Complexity.Registers.DoubleCliquePathBitSize

variable {n m p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

/-- Every ray of the original columns represents at least one physical edge. -/
private theorem ray_edge (r : Ray G) : ∃ e, 0 < r.column e := by
  cases r with
  | path route =>
    obtain ⟨e, he⟩ := uses_some_edge route
    exact ⟨e, by simp [Ray.column, he]⟩
  | slack edge => exact ⟨edge, by simp [Ray.column]⟩

/-- Nonsingularity of the *final* frame rules out zero ray-coefficient columns. -/
private theorem ray_coordinate_positive (S : Start G c l p) (i : Fin p) :
    ∃ j, 0 < S.run.rayCoords i j := by
  by_contra! hz
  have zero (j) : S.run.rayCoords i j = 0 := le_antisymm (hz j) (S.run.rays_nn i j)
  have Azero (k : Fin p) : S.run.frame.A k i = 0 := by
    have h := S.run.rays i k
    simp only [current, zero, mul_zero, Finset.sum_const_zero] at h
    exact_mod_cast h.symm
  have diagonal := congrArg (fun A : Matrix (Fin p) (Fin p) ℤ => A i i) S.run.frame.left
  simp [Matrix.mul_apply, Azero, Matrix.smul_apply, Matrix.one_apply] at diagonal
  exact (Nat.ne_of_gt S.run.frame.positive) (by exact_mod_cast diagonal.symm)

/-- A retained generator cannot have zero capacity on every physical edge. -/
private theorem generator_edge (S : Start G c l p) (i : Fin p) :
    ∃ e, 0 < S.capacity i e := by
  obtain ⟨j, hj⟩ := ray_coordinate_positive S i
  obtain ⟨e, he⟩ := ray_edge (S.ray j)
  have hsum := S.represented i e
  simp only [represented, Start.rows, List.map_ofFn, Fin.sum_ofFn, Function.comp_def] at hsum
  have coeff := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => S.run.rayCoords i j * ((S.ray j).column e : ℚ))
    (fun j _ => mul_nonneg (S.run.rays_nn i j) (Nat.cast_nonneg _)) (Finset.mem_univ j)
  have pos := (mul_pos hj (by exact_mod_cast he : 0 < ((S.ray j).column e : ℚ))).trans_le (coeff.trans_eq hsum)
  exact ⟨e, by exact_mod_cast pos⟩

/-- Before filtering or writing any output, a retained generator's copy count
is bounded by an input edge. This includes slack-only generators. -/
theorem copies_le_capacity {S : Start G c l p} (w : WeightedPiece S) :
    ∃ e, 0 < w.piece.capacity e ∧ w.copies * w.piece.capacity e ≤ c e ∧ w.copies ≤ c e := by
  obtain ⟨e, he⟩ := generator_edge S w.index
  have rec := S.recombine e
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => S.run.b i * (S.capacity i e : ℚ))
    (fun i _ => mul_nonneg (S.run.nonnegative i) (Nat.cast_nonneg _)) (Finset.mem_univ w.index)
  have le := h.trans_eq rec
  change S.run.b w.index * (S.capacity w.index e : ℚ) ≤ c e at le
  rw [←FrameSolver.copies_eq] at le
  have bound : FrameSolver.copies S w.index * S.capacity w.index e ≤ c e := by exact_mod_cast le
  refine ⟨e, ?_⟩
  rw [w.piece_eq,w.copies_eq]
  exact ⟨he,bound,(Nat.le_mul_of_pos_right _ he).trans bound⟩


/-- One multiplication for each child row, in the same order as
`WeightedOutput.join`, including rows whose product will be zero. -/
def writerInputs (solve : UnitMethod n m) {S : Start G c l p} (r : ConeRun S)
    (adm : Admissible G l) : List (ℕ × Route G × ℕ) :=
  r.pieces.flatMap fun w =>
    (pieceWith solve w.piece adm).answer.val.map (fun row => (w.copies,row))

/-- The output of the physical assembly is obtained by multiplying and
filtering these very operands. No multiplicity is expanded into copies. -/
theorem assembled_eq (solve : UnitMethod n m) {S : Start G c l p} (r : ConeRun S)
    (adm : Admissible G l) :
    (assembleWith solve r adm).answer.val =
      RawPaths.positiveCounts ((writerInputs solve r adm).map fun v => (v.2.1,v.1*v.2.2)) := by
  simp only [assembleWith, WeightedOutput.join_spec, writerInputs, List.flatMap_map,
    List.map_flatMap, multiply, List.map_map, Function.comp_def]

/-- The output counter is the physical number of rows visited, including
those discarded. Recursive counters in `scale` and `join` count twice the
length of the rows processed by that particular subcall. Every sublist is
covered here, so the bound also applies to each such intermediate sum. -/
theorem writer_partial_charge (solve : UnitMethod n m) {S : Start G c l p}
    (r : ConeRun S) (adm : Admissible G l) {part : List (ℕ × Route G × ℕ)}
    (sub : part.Sublist (writerInputs solve r adm)) :
    2 * part.length ≤ (assembleWith solve r adm).outputOps ∧
    (assembleWith solve r adm).outputOps ≤
      2*G.nE*(G.nE + 2*(G.nE*(G.nE+1))) := by
  obtain ⟨_,bound,_⟩ := assembleWith_external solve r adm
  refine ⟨?_,bound⟩
  have same : (assembleWith solve r adm).outputOps = 2*(writerInputs solve r adm).length := by
    simp only [assembleWith, WeightedOutput.join_spec, writerInputs, List.flatMap_map,
      Function.comp_def, multiply, List.length_flatMap, List.length_map, List.map_map]
  rw [same]
  exact Nat.mul_le_mul_left 2 sub.length_le

/-- For each multiplication, all three integers fit in the original input
encoding. The first edge need not lie on this path: it supports the column
and bounds its copy count even when the row count vanishes. The second edge
does lie on the path and bounds the scaled and unscaled row counts. -/
theorem writer_input_bounds (solve : UnitMethod n m) {d : Fin G.nE → ℕ}
    {S : Start G d l p} (r : ConeRun S) (adm : Admissible G l)
    (cap : ∀ e, d e ≤ 2 * c e) {v : ℕ × Route G × ℕ}
    (mem : v ∈ writerInputs solve r adm) :
    (∃ e, v.1 ≤ 2 * c e) ∧
    ∃ e, v.2.1.uses e ∧ v.2.2 ≤ v.1*v.2.2 ∧ v.1*v.2.2 ≤ 4*c e := by
  obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
  obtain ⟨edge,_,_,hwcap⟩ := copies_le_capacity w
  refine ⟨⟨edge,hwcap.trans (cap edge)⟩,?_⟩
  let method : FrameSolver.PieceMethod G l 2 := fun g => (pieceWith solve g adm).answer
  have scaled : (z.1, w.copies*z.2) ∈ r.solve method := by
    apply List.mem_flatMap.mpr
    refine ⟨w,hw,?_⟩
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨e,he⟩ := uses_some_edge z.1
  have lower : 0 < w.copies := by
    have pos := w.positive
    rw [←FrameSolver.copies_eq, ←w.copies_eq] at pos
    exact_mod_cast pos
  have bound := (row_le_loadUnits scaled he).trans
    (loadUnits_le (by decide : 0 < 2) ((r.solve_correct method adm (by decide)).1.1) e)
  refine ⟨e,he,Nat.le_mul_of_pos_left _ lower,?_⟩
  change w.copies*z.2 ≤ 4*c e
  change w.copies*z.2 ≤ 2*d e at bound
  have hd := cap e
  omega


/-- The operands of the final writer, on exactly the branch on which the
original solver calls it. The successful opening grid test bypasses it. -/
def eulerWriter (solve : UnitMethod n m) (G : Network n m) (d : Fin G.nE → ℕ)
    (eu : InnerEuler G d) : Option (List (ℕ × Route G × ℕ)) :=
  let cert := StrongBackendDispatch.certified G d
  let check := GridReweight.attempt (by decide : 0 < 2) d cert.value.val cert.value.property
  match check.value with
  | some _ => none
  | none =>
    let a := initial G cert.value.val
    let valid := check_initial G d _ cert.value.property
    let P := prepareCone d eu a valid
    some (writerInputs (S := P.setup.value) solve P.generators (admissible a valid))

private theorem eulerWriter_spec (solve : UnitMethod n m) (G : Network n m)
    (d c : Fin G.nE → ℕ) (eu : InnerEuler G d) (cap : ∀ e, d e ≤ 2*c e)
    {xs} (h : eulerWriter solve G d eu = some xs) :
    (eulerWith solve G d eu).answer.val =
        RawPaths.positiveCounts (xs.map fun v => (v.2.1,v.1*v.2.2)) ∧
    ∀ v ∈ xs, (∃ e, v.1 ≤ 2*c e) ∧
      ∃ e, v.2.1.uses e ∧ v.2.2 ≤ v.1*v.2.2 ∧ v.1*v.2.2 ≤ 4*c e := by
  unfold eulerWriter at h
  dsimp only at h
  unfold eulerWith
  dsimp only
  split
  · simp_all
  · rename_i eqn
    simp only [eqn, Option.some.injEq] at h
    subst xs
    exact ⟨assembled_eq .., fun v mem => writer_input_bounds _ _ _ cap mem⟩

private theorem edge_bits {G : Network n m} (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    (c e).size ≤ PathBitSize.capacityBits c := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun e => 1 + (c e).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  exact (Nat.le_add_left _ _).trans h

/-- With the original `PositiveArity` unit routine, the writer receives the
half-grid assembly directly in the Euler case, or receives that same assembly
on doubled capacities in the general case. For each actual multiplication,
both operands and the (unfiltered) product have at most two more bits than
the capacity input. The emitted records match the same solver call. -/
def ProductsFit (G : Network n m) (c : Fin G.nE → ℕ)
    (xs : List (ℕ × Route G × ℕ)) : Prop := ∀ v ∈ xs,
  v.1.size ≤ PathBitSize.capacityBits c + 2 ∧
  v.2.2.size ≤ PathBitSize.capacityBits c + 2 ∧
  (v.1*v.2.2).size ≤ PathBitSize.capacityBits c + 2

private theorem writer_bits (solve : UnitMethod n m) (G : Network n m)
    (d c : Fin G.nE → ℕ) (eu : InnerEuler G d) (cap : ∀ e, d e ≤ 2*c e)
    {xs} (h : eulerWriter solve G d eu = some xs) :
    (eulerWith solve G d eu).answer.val =
        RawPaths.positiveCounts (xs.map fun v => (v.2.1,v.1*v.2.2)) ∧ ProductsFit G c xs := by
  obtain ⟨eqn, bounds⟩ := eulerWriter_spec solve G d c eu cap h
  refine ⟨eqn,fun v mem => ?_⟩
  obtain ⟨⟨e,co⟩,f,_,small,prod⟩ := bounds v mem
  have fits {a} (e : Fin G.nE) (bd : a ≤ 4*c e) : a.size ≤ PathBitSize.capacityBits c + 2 :=
    (size_of_grid_count (by decide : 4 ≤ 4) bd).trans (Nat.add_le_add_right (edge_bits c e) 2)
  exact ⟨fits e (by omega), fits f (small.trans prod), fits f prod⟩

theorem euler_writer_bits (hn : 0 < n) (hm : 0 < m) (backend : PositiveArity.Large)
    (G : Network n m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) {xs}
    (h : eulerWriter (PositiveArity.unit hn hm backend) G c even = some xs) :
    (PositiveArity.euler hn hm backend G c even).answer.val =
        RawPaths.positiveCounts (xs.map fun v => (v.2.1,v.1*v.2.2)) ∧ ProductsFit G c xs :=
  writer_bits _ _ _ _ _ (fun e => by omega) h

def generalWriter (hn : 0 < n) (hm : 0 < m) (backend : PositiveArity.Large)
    (G : Network n m) (c : Fin G.nE → ℕ) :=
  eulerWriter (PositiveArity.unit hn hm backend) G (StrongSparseSpectrum.doubledTable c)
    ((StrongSparseSpectrum.doubledTable_eq c).symm ▸ innerEuler_doubleCapacity c)

theorem general_writer_bits (hn : 0 < n) (hm : 0 < m) (backend : PositiveArity.Large)
    (G : Network n m) (c : Fin G.nE → ℕ) {xs} (h : generalWriter hn hm backend G c = some xs) :
    (PositiveArity.general hn hm backend G c).answer.val =
        RawPaths.positiveCounts (xs.map fun v => (v.2.1,v.1*v.2.2)) ∧ ProductsFit G c xs := by
  apply writer_bits _ _ (StrongSparseSpectrum.doubledTable c) c _ _ h
  intro e
  rw [StrongSparseSpectrum.doubledTable_eq]
  rfl

end Multiflow.DoubleClique.FinalOutputBits
