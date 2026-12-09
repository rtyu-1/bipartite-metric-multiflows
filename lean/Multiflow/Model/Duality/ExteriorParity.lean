import Multiflow.Model.Networks.PhysicalExterior
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

/-! # Parity of a physical Γ potential and the original two-unit price gap -/
namespace Multiflow.Gamma

def midpointFlag (x : Label) : Nat := if 7 ≤ x.val then 1 else 0

private theorem dist_parity : ∀ x y : Label,
    dist x y ≡ midpointFlag x + midpointFlag y [MOD 2] := by decide

/-- Weighted incidence degree, counting a loop twice. -/
def degreeAt {V : Type u} [DecidableEq V] (v : V) : List (SupplyEdge V) → Nat
  | [] => 0
  | e :: es => (if e.src = v then e.capacity else 0) +
      (if e.dst = v then e.capacity else 0) + degreeAt v es

private def incidenceCost {V : Type u} (f : V → Label) : List (SupplyEdge V) → Nat
  | [] => 0
  | e :: es => e.capacity * (midpointFlag (f e.src) + midpointFlag (f e.dst)) +
      incidenceCost f es

private theorem cost_parity {V : Type u} (f : V → Label) (es : List (SupplyEdge V)) :
    cost f es ≡ incidenceCost f es [MOD 2] := by
  induction es with
  | nil => rfl
  | cons e es ih => exact ((dist_parity _ _).mul_left e.capacity).add ih

private theorem incidence_sum {V : Type u} [DecidableEq V] (f : V → Label)
    (all : Finset V) (es : List (SupplyEdge V))
    (cover : ∀ e ∈ es, e.src ∈ all ∧ e.dst ∈ all) :
    incidenceCost f es = ∑ v ∈ all, degreeAt v es * midpointFlag (f v) := by
  induction es with
  | nil => simp [incidenceCost, degreeAt]
  | cons e es ih =>
    obtain ⟨hs, ht⟩ := cover e (by simp)
    have inRest := ih (fun g hg => cover g (List.mem_cons_of_mem _ hg))
    have weighted (w : V) (hw : w ∈ all) :
        (∑ v ∈ all, (if w = v then e.capacity else 0) * midpointFlag (f v)) =
          e.capacity * midpointFlag (f w) := by
      simp [ite_mul, hw]
    simp only [incidenceCost, degreeAt, Nat.add_mul, Finset.sum_add_distrib, weighted _ hs,
      weighted _ ht, inRest, Nat.mul_add]

/-- It suffices that every vertex with a midpoint label has even degree.
No parity restriction is needed on capacities at naturally labelled terminals. -/
theorem even_cost {V : Type u} [DecidableEq V] (es : List (SupplyEdge V)) (f : V → Label)
    (h : ∀ v, 7 ≤ (f v).val → 2 ∣ degreeAt v es) : 2 ∣ cost f es := by
  let all := (es.map SupplyEdge.src ++ es.map SupplyEdge.dst).toFinset
  have cover (e : SupplyEdge V) (he : e ∈ es) : e.src ∈ all ∧ e.dst ∈ all := by
    constructor
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩))
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  have hi : 2 ∣ incidenceCost f es := by
    rw [incidence_sum f all es cover]
    apply Finset.dvd_sum
    intro v _
    by_cases hm : 7 ≤ (f v).val
    · exact dvd_mul_of_dvd_left (h v hm) _
    · simp [midpointFlag, hm]
  exact Nat.dvd_of_mod_eq_zero (Eq.trans (show cost f es % 2 = incidenceCost f es % 2 from cost_parity f es) (Nat.mod_eq_zero_of_dvd hi))

end Multiflow.Gamma

namespace Multiflow.LevelZero.DeletedStar

open Multiflow.Gamma (Label cost degreeAt even_cost)

variable {W : Type u} (G : DeletedStar W)

/-- Natural terminals are the only sites which may have odd supply degree. -/
def naturalTerminal (v : Option (Site W)) : Prop :=
  ∃ w l, v = some (.other w) ∧ G.fixed w = some l ∧ l.val < 7

/-- Derive the original comparison on the graph itself from its minimum,
uniqueness at the four local sites, and Euler parity. -/
theorem bounds_of_euler_minimum [DecidableEq (Option (Site W))] (target : Int)
    (evenTarget : target % 2 = 0)
    (euler : ∀ v, ¬ G.naturalTerminal v → 2 ∣ degreeAt v G.originalGraph)
    (minimum : ∀ p f z, target ≤ (cost (G.extend p f z) G.originalGraph : Int))
    (uniqueStar : ∀ p f z, (cost (G.extend p f z) G.originalGraph : Int) = target →
      z = 0 ∧ p = ⟨0,0,0⟩)
    (splits : ∀ p f k, target - 2 ≤ (cost (G.assign p f) (G.splitGraph k) : Int)) :
    G.GraphBounds target := by
  refine ⟨?_, splits⟩
  intro p f z
  have hm := minimum p f z
  split
  · omega
  · rename_i different
    have hn : (cost (G.extend p f z) G.originalGraph : Int) ≠ target :=
      fun h => different (uniqueStar p f z h)
    have he := even_cost G.originalGraph (G.extend p f z) (by
      intro v hv
      apply euler
      rintro ⟨w,l,rfl,hfix,hsmall⟩
      simp [extend, assign, hfix] at hv
      omega)
    obtain ⟨k, hk⟩ := he
    omega

end Multiflow.LevelZero.DeletedStar
