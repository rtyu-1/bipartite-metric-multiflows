import Multiflow.Complexity.Pricing.DoubleCliqueProjectionGramBits
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionExecution
import Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

/-! Bit lengths inside each layer of the original Gram–Schmidt routine.
Both inner products are included, along with every intermediate subtraction
and multiplication used to write the residual and signed coefficients. -/
namespace Multiflow.DoubleClique.ProjectionLayerBits

open CapacityRays RawPriceProgress RawPriceProjection
open Multiflow.AlgorithmArithmeticCG (Fits ZVec castVec)
open Multiflow.AlgorithmArithmeticCG.TraceBits
open ProjectionGramBits
open private dot Decomp Decomp.coeff Decomp.residual Frame Frame.cons Frame.nil applyFrame frame entry entry_spec
  from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

variable {n m : ℕ} {G : Network n m}

def layerBits (d A : ℕ) := 2*((A+A+1)*d) + 2*A+1

structure DotBounds {d : ℕ} (v w : Fin d → ℚ) (B : ℕ) : Prop where
  term : ∀ i, Fits B (v i*w i)
  partialSum : ∀ l : List (Fin d), l.length ≤ d → Fits B ((l.map fun i => v i*w i).sum)
  total : Fits B (dot v w)

/-- The intermediate quantities evaluated by `extend` on these two cached
decompositions. The rule for a zero divisor is the one used by Lean's rationals. -/
structure LayerBounds {rs : List (Ray G)} {r : Ray G} {x : Fin G.nE → ℚ}
    (old : Decomp rs x) (pivot : Decomp rs (column r)) (B : ℕ) : Prop where
  numerator : DotBounds (fun i => (Decomp.residual old)[i]) (fun i => (Decomp.residual pivot)[i]) B
  denominator : DotBounds (fun i => (Decomp.residual pivot)[i]) (fun i => (Decomp.residual pivot)[i]) B
  update :
    let w := fun i : Fin G.nE => (Decomp.residual pivot)[i]
    let v := fun i : Fin G.nE => (Decomp.residual old)[i]
    let k := dot v w / dot w w
    Fits B k ∧
      (∀ i, Fits B (k*w i) ∧ Fits B (v i-k*w i)) ∧
      (∀ j : Fin rs.length, Fits B (k*(Decomp.coeff pivot)[j]) ∧ Fits B ((Decomp.coeff old)[j]-k*(Decomp.coeff pivot)[j]))

private theorem dot_bounds {d A : ℕ} (v w : Fin d → ℚ)
    (a : ∀ i, Fits A (v i)) (b : ∀ i, Fits A (w i)) : DotBounds v w (layerBits d A) := by
  have term (i) := Fits.product (a i) (b i)
  constructor
  · intro i
    exact (term i).widen (by unfold layerBits; omega)
  · intro l hl
    have h := Fits.listSum l (fun i => v i*w i) (A+A) (fun i _ => term i)
    have le := Nat.mul_le_mul_left (A+A+1) hl
    exact h.widen (by unfold layerBits; omega)
  · exact (Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ term).widen (by unfold layerBits; omega)

theorem layer_bounds {rs : List (Ray G)} {r : Ray G} {x : Fin G.nE → ℚ}
    (old : Decomp rs x) (pivot : Decomp rs (column r)) (A : ℕ)
    (oldA : (∀ i : Fin rs.length, Fits A (Decomp.coeff old)[i]) ∧ (∀ i : Fin G.nE, Fits A (Decomp.residual old)[i]))
    (pivotA : (∀ i : Fin rs.length, Fits A (Decomp.coeff pivot)[i]) ∧ (∀ i : Fin G.nE, Fits A (Decomp.residual pivot)[i])) :
    LayerBounds old pivot (layerBits G.nE A) := by
  let v (i : Fin G.nE) := (Decomp.residual old)[i]
  let w (i : Fin G.nE) := (Decomp.residual pivot)[i]
  let num := dot v w
  let den := dot w w
  let k := num/den
  let D := (A+A+1)*G.nE
  have nums : Fits D num := Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (fun i => Fits.product (oldA.2 i) (pivotA.2 i))
  have dens : Fits D den := Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (fun i => Fits.product (pivotA.2 i) (pivotA.2 i))
  have quot : Fits (D+D) k := Fits.quotient nums dens
  have entry {v w : ℚ} (hv : Fits A v) (hw : Fits A w) :
      Fits (layerBits G.nE A) (k*w) ∧ Fits (layerBits G.nE A) (v-k*w) := by
    have prod := Fits.product quot hw
    have sub := Fits.addends hv (Fits.opposite prod)
    exact ⟨prod.widen (by dsimp only [layerBits,D]; omega),
      by simpa only [sub_eq_add_neg] using sub.widen (b := layerBits G.nE A) (by dsimp only [layerBits,D]; omega)⟩
  exact ⟨dot_bounds v w oldA.2 pivotA.2, dot_bounds w w pivotA.2 pivotA.2,
    quot.widen (by dsimp only [layerBits,D]; omega),
    fun i => entry (oldA.2 i) (pivotA.2 i), fun j => entry (oldA.1 j) (pivotA.1 j)⟩

/-- All arithmetic layers visited when applying an already built frame. -/
def ApplicationBounds : {rs : List (Ray G)} → Frame G rs → (Fin G.nE → ℚ) → ℕ → Prop
  | _, .nil, _, _ => True
  | _, .cons _ rest pivot, x, B =>
    ApplicationBounds rest x B ∧ LayerBounds (applyFrame rest x).1 pivot B

private theorem independent_tail (r : Ray G) (rs : List (Ray G))
    (li : LinearIndependent ℚ (fun i : Fin (r::rs).length => column ((r::rs).get i))) :
    LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)) := by
  exact li.comp Fin.succ (Fin.succ_injective _)

theorem application_bounds {rs : List (Ray G)} (f : Frame G rs)
    (li : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (u : ZVec G.nE) (L : ℕ) (hL : 1 ≤ L) (hu : ∀ e, |u e| ≤ 2^L) :
    ApplicationBounds f (castVec u) (layerBits G.nE (projectionBits G.nE L)) := by
  induction f with
  | nil => trivial
  | @cons rs r rest pivot ih =>
    have tail := independent_tail r rs li
    exact ⟨ih tail, layer_bounds _ _ _ (decomp_fits rs tail u L hu _)
      (pivot_fits rs tail r L hL pivot)⟩

/-- Rebuilding the frame itself applies each shorter frame to the next
physical column. The entries read by the builder equal that column. -/
def ConstructionBounds : (rs : List (Ray G)) → ℕ → Prop
  | [], _ => True
  | r::rs, B => ConstructionBounds rs B ∧
    ApplicationBounds (frame rs).1 (fun e : Fin G.nE => ((Vector.ofFn (entry r))[e]).1) B

theorem construction_bounds (rs : List (Ray G))
    (li : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (L : ℕ) (hL : 1 ≤ L) : ConstructionBounds rs (layerBits G.nE (projectionBits G.nE L)) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    have tail := independent_tail r rs li
    let u : ZVec G.nE := fun e => (r.column e : ℤ)
    have eq : (fun e : Fin G.nE => ((Vector.ofFn (entry r))[e]).1) = castVec u := by
      funext e
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, (entry_spec r e).1]
      simp [castVec, u, column]
    have hu (e) : |u e| ≤ (2:ℤ)^L := by
      have h : (r.column e : ℤ) ≤ 2 := by exact_mod_cast column_le_two r e
      have h' : |u e| ≤ (2:ℤ)^1 := by simpa [u] using h
      exact h'.trans (pow_le_pow_right₀ (by norm_num) hL)
    refine ⟨ih tail, ?_⟩
    rw [eq]
    exact application_bounds (frame rs).1 tail u L hL hu

/-- A bound from the original capacities suffices for every Gram–Schmidt
rebuild and application encountered in the full price search. -/
theorem visited_layer_bounds (c : Fin G.nE → ℕ) (H : ℕ) (bounded : RawPriceLoop.Oracle G H)
    (L : ℕ) (hL : 1 ≤ L) (hc : ∀ e, c e ≤ 2^L) :
    ∀ a ∈ ProjectionExecution.visited c H bounded,
      let B := layerBits G.nE (projectionBits G.nE L)
      ConstructionBounds a.rays B ∧
        ApplicationBounds (frame a.rays).1 (fun e => (c e : ℚ)) B := by
  intro a _
  let u : ZVec G.nE := fun e => (c e : ℤ)
  have hu (e) : |u e| ≤ (2:ℤ)^L := by
    simpa [u] using (show (c e : ℤ) ≤ (2:ℤ)^L by exact_mod_cast hc e)
  have same : castVec u = fun e => (c e : ℚ) := by funext e; simp [castVec,u]
  exact ⟨construction_bounds _ a.independent L hL, same ▸ application_bounds _ a.independent u L hL hu⟩

end Multiflow.DoubleClique.ProjectionLayerBits
