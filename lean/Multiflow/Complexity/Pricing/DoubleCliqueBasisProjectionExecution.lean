import Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution
import Multiflow.Complexity.Registers.DoubleCliqueConeSupportStreamBits
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! The physical basis-membership test in both positive-basis insertion and
slack completion. Its zero residual test visits coordinates in increasing
order, stopping at its first nonzero value. -/
namespace Multiflow.DoubleClique.BasisProjectionExecution

open CapacityRays RawPriceProgress RawPriceProjection SupportPivot
open ProjectionArithmeticExecution ProjectionLayerBits ProjectionGramBits
open Multiflow.AlgorithmArithmeticCG (Fits)
open private Frame frame applyFrame Decomp Decomp.coeff Decomp.residual entry entry_spec
  from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private Position Position.inside Position.outside locate projectRay from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private RawProjectionBits.natFits from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits
open private ProjectionArithmeticExecution.applyCode ProjectionArithmeticExecution.apply_value
  ProjectionArithmeticExecution.build ProjectionArithmeticExecution.build_value
  ProjectionArithmeticExecution.build_width ProjectionArithmeticExecution.apply_width
  ProjectionArithmeticExecution.cells ProjectionArithmeticExecution.column_eq
  ProjectionArithmeticExecution.each ProjectionArithmeticExecution.allEach
  ProjectionArithmeticExecution.cast_bounds ProjectionArithmeticExecution.append
  ProjectionArithmeticExecution.build_work ProjectionArithmeticExecution.apply_work_le
  ProjectionArithmeticExecution.work_append ProjectionArithmeticExecution.work_each
  ProjectionArithmeticExecution.CellBounds from Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution

variable {n m : ℕ} {G : Network n m}

private def zeros {d : ℕ} (w : Fin d → ℚ) : List (Fin d) → Bool × List Op
  | [] => (true,[])
  | i::is =>
    if w i=0 then
      let tail := zeros w is
      (tail.1, .testZero (w i)::tail.2)
    else (false,[.testZero (w i)])

private theorem zero_spec {d : ℕ} (w : Fin d → ℚ) (is : List (Fin d)) :
    (zeros w is).1 = true ↔ ∀ i ∈ is, w i=0 := by
  induction is with
  | nil => simp [zeros]
  | cons i is ih =>
    by_cases h : w i=0 <;> simp [zeros,h,ih]

private theorem zero_width {d W : ℕ} (w : Fin d → ℚ) (h : ∀ i, Fits W (w i)) (is : List (Fin d)) :
    Within W (zeros w is).2 := by
  have hz : Fits W (0:ℚ) := by simpa using RawProjectionBits.natFits (b:=W) (x:=0) (Nat.zero_le _)
  have test (i : Fin d) : Within W [.testZero (w i)] := by
    intro e he q hq
    obtain rfl := List.mem_singleton.mp he
    simp only [Op.registers,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact h i
    · exact hz
  induction is with
  | nil => simp [zeros,Within]
  | cons i is ih =>
    by_cases he : w i=0
    · simpa only [zeros,if_pos he] using ProjectionArithmeticExecution.append (test i) ih
    · simpa only [zeros,if_neg he] using test i

private theorem zero_work {d : ℕ} (w : Fin d → ℚ) (is : List (Fin d)) :
    work (zeros w is).2 ≤ is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : w i=0
    · simp only [zeros,if_pos h,List.length_cons]
      change 1+work (zeros w is).2 ≤ is.length+1
      omega
    · simp only [zeros,if_neg h,List.length_cons]
      change 1 ≤ is.length+1
      omega

private def project {rs : List (Ray G)} (f : Frame G rs) (r : Ray G) : Decomp rs (column r) × List Op :=
  let x := fun e : Fin G.nE => ((ProjectionArithmeticExecution.cells r)[e]).1
  let d := ProjectionArithmeticExecution.applyCode f x
  (ProjectionArithmeticExecution.column_eq r ▸ d.1,
    ProjectionArithmeticExecution.each (fun e => [.entry (x e)])++d.2)

private theorem project_value {rs : List (Ray G)} (f : Frame G rs) (r : Ray G) :
    (project f r).1 = (projectRay f r).1 := by
  simp only [project,projectRay,ProjectionArithmeticExecution.cells,ProjectionArithmeticExecution.apply_value]

/-- The optional coefficient table comprises all computational fields of
the inside/outside result. -/
def output (B : Basis G) (r : Ray G) : Position B r → Option (Fin B.size → ℚ)
  | .outside _ => none
  | .inside a _ => some a

def run (B : Basis G) (r : Ray G) : Option (Fin B.size → ℚ) × List Op :=
  let rs := List.ofFn B.ray
  let idx : Fin rs.length ≃ Fin B.size := finCongr List.length_ofFn
  let f := ProjectionArithmeticExecution.build rs
  let d := project f.1 r
  let ok := zeros (fun e : Fin G.nE => (Decomp.residual d.1)[e]) (List.finRange G.nE)
  let before := f.2++d.2++ok.2
  if ok.1 then
    let a := Vector.ofFn fun i : Fin B.size => (Decomp.coeff d.1)[idx.symm i]
    (some (fun i => a[i]),before++ProjectionArithmeticExecution.each (fun i => [.entry a[i]]))
  else (none,before)

set_option maxHeartbeats 1200000 in
theorem value (B : Basis G) (r : Ray G) : (run B r).1 = output B r (locate B r).1 := by
  unfold run locate
  simp only [ProjectionArithmeticExecution.build_value,project_value]
  split <;> rename_i h
  · have z := (zero_spec _ _).mp h
    have all := fun e => z e (List.mem_finRange e)
    rw [dif_pos all]
    rfl
  · have no : ¬ ∀ e : Fin G.nE, (Decomp.residual (projectRay (frame (List.ofFn B.ray)).1 r).1)[e]=0 := by
      intro z
      apply h
      exact (zero_spec _ _).mpr fun e _ => z e
    rw [dif_neg no]
    rfl

/-- The dimension bound is independent of the weights already carried by
the current basis and hence applies at every subsequently entered call. -/
theorem registers (B : Basis G) (r : Ray G) :
    ∀ e∈(run B r).2, ∀ q∈e.registers,
      InputPolynomial.numdenWidth q ≤ 100*(2+G.nE)^3 := by
  let W := layerBits G.nE (projectionBits G.nE 1)
  have pos : 1≤W := by unfold W layerBits; omega
  let rs := List.ofFn B.ray
  let x := fun e : Fin G.nE => ((ProjectionArithmeticExecution.cells r)[e]).1
  have hx (e) : Fits W (x e) := by
    change Fits W ((fun i : Fin G.nE => ((ProjectionArithmeticExecution.cells r)[i]).1) e)
    rw [ProjectionArithmeticExecution.column_eq]
    exact RawProjectionBits.natFits ((column_le_two r e).trans
      (by simpa using Nat.pow_le_pow_right (by decide : 0<2) pos))
  obtain ⟨hb,ha⟩ := ConeSupportStreamBits.locate_layers B r
  obtain ⟨old,stored⟩ := ProjectionArithmeticExecution.build_width rs pos hb
  obtain ⟨app,dec⟩ := ProjectionArithmeticExecution.apply_width _ x hx stored ha
  have cast := ProjectionArithmeticExecution.cast_bounds (ProjectionArithmeticExecution.column_eq r) _ dec
  change ProjectionArithmeticExecution.CellBounds W (projectRay (frame rs).1 r).1 at cast
  have read {d : ℕ} (f : Fin d → ℚ) (hf : ∀ i, Fits W (f i)) :
      Within W (ProjectionArithmeticExecution.each (fun i => [.entry (f i)])) := by
    apply ProjectionArithmeticExecution.allEach
    intro i e he q hq
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp hq
    exact hf i
  have all : Within W (run B r).2 := by
    unfold run
    dsimp only
    simp only [ProjectionArithmeticExecution.build_value,project_value]
    have before := ProjectionArithmeticExecution.append
      (ProjectionArithmeticExecution.append old (ProjectionArithmeticExecution.append (read x hx) app))
      (zero_width _ cast.1 (List.finRange G.nE))
    split
    · apply ProjectionArithmeticExecution.append before
      apply read
      intro i
      simpa only [Fin.getElem_fin,Vector.getElem_ofFn] using cast.2 ((finCongr List.length_ofFn).symm i)
    · exact before
  intro e he q hq
  apply (InputPolynomial.fits_length (all e he q hq)).trans
  unfold W layerBits projectionBits
  ring_nf
  omega

private theorem project_work {rs : List (Ray G)} (f : Frame G rs) (r : Ray G) :
    work (project f r).2 ≤ (projectRay f r).2 := by
  simp only [project,projectRay,ProjectionArithmeticExecution.work_append]
  rw [ProjectionArithmeticExecution.work_each (k:=0) _ (fun _ => rfl),Nat.mul_zero,Nat.zero_add]
  exact (ProjectionArithmeticExecution.apply_work_le _ _).trans (Nat.le_add_right _ _)

private theorem source_work (B : Basis G) (r : Ray G) :
    (locate B r).2 = (frame (List.ofFn B.ray)).2+
      (projectRay (frame (List.ofFn B.ray)).1 r).2+(2*G.nE+1) := by
  unfold locate
  dsimp only
  split <;> rfl

theorem charge (B : Basis G) (r : Ray G) :
    work (run B r).2 ≤ (locate B r).2 := by
  rw [source_work]
  let rs := List.ofFn B.ray
  let f := (frame rs).1
  let w := fun e : Fin G.nE => (Decomp.residual (projectRay f r).1)[e]
  have hz := zero_work w (List.finRange _)
  rw [List.length_finRange] at hz
  have hb := ProjectionArithmeticExecution.build_work rs
  have ha := project_work f r
  have due := Nat.add_le_add (Nat.add_le_add hb ha) (hz.trans (by omega : G.nE ≤ 2*G.nE+1))
  unfold run
  dsimp only
  simp only [ProjectionArithmeticExecution.build_value,project_value]
  split <;> simp only [ProjectionArithmeticExecution.work_append]
  · rw [ProjectionArithmeticExecution.work_each (k:=0) _ (fun _ => rfl),Nat.mul_zero,Nat.add_zero]
    exact due
  · exact due

end Multiflow.DoubleClique.BasisProjectionExecution
