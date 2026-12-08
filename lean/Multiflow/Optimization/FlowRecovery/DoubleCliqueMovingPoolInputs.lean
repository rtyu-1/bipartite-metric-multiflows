import Multiflow.Complexity.Registers.DoubleCliqueMovingSelectionExecution
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! Bound the raw natural counts before the divisions that create path and
slack weights. Bounds on reduced quotients alone do not imply bounds on
their integer inputs. -/
namespace Multiflow.DoubleClique.MovingPoolInputs
open OptimizedPricing ProjectionQueryBits ProjectionSearchBits InputPolynomial
open private ProjectionInputBits.width ProjectionInputBits.height ProjectionInputBits.Site
  ProjectionInputBits.Site.mk ProjectionInputBits.prec ProjectionInputBits.width_polynomial
  from Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
open private loadUnits_le sublist_loadUnits_le row_le_loadUnits uses_some_edge
  from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
open private product_size from Multiflow.Complexity.Registers.DoubleCliqueGridPathReadBits
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private RawProjectionBits.natFits from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits
variable {n m : ℕ} {G : Network n m}

structure Inputs (hn : 0<n) (hm : 0<m) (b : Fin G.nE→ℕ) (W : ℕ) : Prop where
  den : numdenWidth ((RoundedGridReply.reply hn hm b).den : ℚ)≤W
  cap : ∀ e, numdenWidth (b e : ℚ)≤W
  row : ∀ r∈(RoundedGridReply.reply hn hm b).paths, numdenWidth (r.2 : ℚ)≤W
  subtotal : ∀ part, part.Sublist (RoundedGridReply.reply hn hm b).paths →
    ∀ e, numdenWidth (RawPaths.loadUnits part e : ℚ)≤W

private theorem cast {x W : ℕ} (size : x.size+1≤W) : numdenWidth (x:ℚ)≤W :=
  (fits_length (RawProjectionBits.natFits (Nat.lt_size_self x).le)).trans size

theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ)
      (a : ProjectionExecution.Visit G), Inputs hn hm (queryAt t a.rays) (C*(input G c)^k) := by
  obtain ⟨C,k,poly⟩ := ProjectionInputBits.width_polynomial
  refine ⟨C,k,?_⟩
  intro n m hn hm G c t a
  let b := queryAt t a.rays
  let p := RoundedGridReply.reply hn hm b
  let W := C*(input G c)^k
  have room := poly (ProjectionInputBits.Site.mk n m G c a.rays.length a.dimension)
  change ProjectionInputBits.width G (ProjectionInputBits.prec c) a.rays.length≤W at room
  let D := (GridArcs.denominator G).size
  let B := (cap G).size
  have total : D+B+1≤W := by
    dsimp only [D,B,ProjectionInputBits.width] at *
    omega
  have spec := RoundedGridReply.reply_spec hn hm b
  have gd : p.den=GridArcs.denominator G := spec.2.1
  have hden : p.den.size=D := congrArg Nat.size gd
  have positive : 0<p.den := gd ▸ GridArcs.denominator_pos G
  have large : BoundedQuery.upper b ≤ cap G := (Nat.le_succ _).trans (upper_le _ (queryAt_legal t a.rays a.dimension))
  have hb (e) : (b e).size≤B := Nat.size_le_size ((BoundedQuery.le_upper b e).trans large)
  have onEdge (e) : (RawPaths.loadUnits p.paths e).size ≤ D+B :=
    (Nat.size_le_size (loadUnits_le positive spec.2.2.2.1 e)).trans
      ((product_size _ _).trans (Nat.add_le_add hden.le (hb e)))
  change Inputs hn hm b W
  refine ⟨cast (by change p.den.size+1≤W; omega),fun e => cast (by have := hb e; omega),?_,?_⟩
  · intro r listed
    obtain ⟨e,used⟩ := uses_some_edge r.1
    exact cast (by have := (Nat.size_le_size (row_le_loadUnits listed used)).trans (onEdge e); omega)
  · intro part sub e
    exact cast (by have := (Nat.size_le_size (sublist_loadUnits_le sub e)).trans (onEdge e); omega)

end Multiflow.DoubleClique.MovingPoolInputs
