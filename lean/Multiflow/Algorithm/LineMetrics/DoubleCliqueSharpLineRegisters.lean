import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineHalf
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! Integer intermediates in the physical line-metric rounding. Any partial
path table has a signed edge numerator bounded by twice the input capacity.
The odd orientation, signed sum, division by two and subsequent bottleneck
subtractions satisfy bounds on the original edge identifiers. -/
namespace Multiflow.DoubleClique.LineFlow

open GeneratorAssembly RawPaths
open private signs signs_eq from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineNumerator
open private Multiflow.DoubleClique.LineFlow.edges_nodup Multiflow.DoubleClique.LineFlow.abs_signal from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
open private sublist_loadUnits_le size_of_grid_count from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
open private minimum from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
variable {n m : ℕ} {G : Network n m}

private theorem feasible_part {c : E G → ℕ} {ps part : Counts G} (top : Feasible G c (interpret 2 ps))
    (sub : part.Sublist ps) : Feasible G c (interpret 2 part) := by
  refine ⟨nonneg_interpret 2 part,?_⟩
  intro e
  apply le_trans _ (top.2 e)
  simp only [load_interpret]
  exact div_le_div_of_nonneg_right (by exact_mod_cast sublist_loadUnits_le sub e) (by norm_num)

private theorem abs_nat {z : ℤ} {u : ℕ} (h : |z|≤(u:ℤ)) : z.natAbs≤u :=
  Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using h)

/-- This also bounds the signed contribution of one route, or any suffix of
the route table still to be accumulated by numerator. -/
theorem numerator_part_bits (score : Terminal n m→ℕ) (ps : Counts G) (c : E G→ℕ)
    (top : Feasible G c (interpret 2 ps)) (part : Counts G) (sub : part.Sublist ps) (e : E G) :
    (numerator score part e).natAbs.size ≤ (c e).size+2 := by
  have h := (numerator_valid score part c (feasible_part top sub)).2 e
  have width : (numerator score part e).natAbs≤2*c e := abs_nat (by simpa using h)
  exact size_of_grid_count (by decide : 2≤4) width

/-- During the route scan every partial signed incidence is zero or a unit sign. -/
theorem signs_part (r : Route G) (walk : List (E G × V G)) (part : walk.Sublist r.steps) (e : E G) :
    |signs G e walk|≤1 := by
  have nd := (part.map Prod.fst).nodup (Multiflow.DoubleClique.LineFlow.edges_nodup r.walksTo r.simple)
  have eq := congrArg abs (signs_eq e walk)
  rw [Multiflow.DoubleClique.LineFlow.abs_signal walk nd e] at eq
  by_cases mem : e∈walk.map Prod.fst
  · rw [if_pos mem] at eq
    exact_mod_cast eq.le
  · rw [if_neg mem] at eq
    have zero : |signs G e walk|=0 := by exact_mod_cast eq
    omega

/-- Signed arc entries actually passed from the half-flow to the physical
path decomposition, before and after taking the integer quotient. -/
theorem rounding_registers (score : Terminal n m→ℕ) (ps : Counts G) (c : E G→ℕ)
    (top : Optimal G c (interpret 2 ps)) (e : E G) :
    let x := numerator score ps
    let z := (oddOrientation G x (numerator_valid score ps c top.1).1).val
    (z e).natAbs≤1 ∧ (x e+z e).natAbs.size≤(c e).size+2 ∧
      (roundArc x z e).natAbs≤c e ∧ (roundArc x z e).natAbs.size≤(c e).size := by
  let x := numerator score ps
  let o := oddOrientation G x (numerator_valid score ps c top.1).1
  let z := o.val
  have hc := (numerator_valid score ps c top.1).2
  have hz := o.property.1 e
  have sign : (z e).natAbs≤1 := by
    change (if x e % 2=0 then z e=0 else z e=1 ∨ z e = -1) at hz
    split at hz
    · rw [hz]; decide
    · rcases hz with h | h <;> rw [h] <;> decide
  obtain ⟨twice,low⟩ := roundArc_spec o.property.1 hc e
  have bound : (roundArc x z e).natAbs≤c e := abs_nat low
  have sum : (x e+z e).natAbs≤2*c e := by
    rw [←twice,Int.natAbs_mul]
    exact Nat.mul_le_mul_left 2 bound
  exact ⟨sign,size_of_grid_count (by decide : 2≤4) sum,bound,Nat.size_le_size bound⟩

/-- Any number of physical bottleneck removals stays below the original
per-edge capacities, including the actual minimum read at the next step. -/
theorem peeling_registers {limit : ℕ} (finder : SupportFinder G limit) (start cap : E G→ℕ)
    (initial : ∀ e,start e≤cap e) (steps : List (List (E G) × ℕ)) :
    let residual := steps.foldl (fun d item => finder.subtract d item.1 item.2) start
    (∀ e, residual e≤cap e ∧ (residual e).size≤(cap e).size) ∧
    ∀ (es : List (E G)) (ne : es≠[]) (e : E G), e∈es → (minimum residual es ne).val.size≤(cap e).size := by
  induction steps generalizing start with
  | nil =>
    refine ⟨fun e => ⟨initial e,Nat.size_le_size (initial e)⟩,?_⟩
    intro es ne e mem
    exact Nat.size_le_size (((minimum start es ne).property.2 e mem).trans (initial e))
  | cons item tail ih =>
    apply ih
    intro e
    change finder.subtract start item.1 item.2 e≤cap e
    rw [finder.subtract_eq]
    have := initial e
    split <;> omega

end Multiflow.DoubleClique.LineFlow
