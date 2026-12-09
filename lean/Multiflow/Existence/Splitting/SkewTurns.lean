import Multiflow.Model.Networks.PhysicalExterior
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The last two ABB orders on the one-sided skew stock

The Level-0 inequalities leave only `(t,third)` and its reverse. For these
orders the two nonlive blockers have joint deficit at most two on an actual
skew stock whose turns obey the endpoint-label restrictions listed
in `permitted` below. The proof combines three balance identities
for the weights on those turns.
-/
namespace Multiflow.LevelZero.SkewTurns
open Multiflow.Gamma (Label)

inductive Turn where
  | armLive | arm₁ | arm₂
  | a₁ | a₂ | b₁ | b₂ | outerA | outerB

/-- Port 0 is the live neighbor, 1 and 2 are the two exterior ports.
A fragment starting at the actual true arm has no exterior prefix. -/
def ports : Turn → Option (Fin 3) × Fin 3
  | .armLive => (none, 0)
  | .arm₁ => (none, 1)
  | .arm₂ => (none, 2)
  | .a₁ | .b₁ => (some 0, 1)
  | .a₂ | .b₂ => (some 0, 2)
  | .outerA | .outerB => (some 1, 2)

def permitted : Turn → List (Label × Label)
  | .armLive | .arm₁ | .arm₂ => [(2,1)]
  | .a₁ | .a₂ => [(1,2),(1,3)]
  | .b₁ | .b₂ => [(4,5)]
  | .outerA => [(1,2),(2,1),(1,3),(3,1)]
  | .outerB => [(4,5),(5,4)]

/-- Pins of the second or third blocker, in ordinary-port order. -/
def pin (k : ABBOrder) (third : Bool) : Fin 3 → Label
  | 0 => if third then k.types.thd else k.types.snd
  | 1 => if third then k.types.thd else 2
  | _ => if third then 2 else k.types.snd

/-- Upper reward of one unit fragment from its two known exterior endpoint
distances. The true-arm fragment omits its first distance. -/
def coefficient (k : ABBOrder) (third : Bool) (turn : Turn) (ends : Label × Label) : Int :=
  let (u,v) := ports turn
  4 - (match u with
       | none => 0
       | some i => d (pin k third i) ends.1) - d (pin k third v) ends.2

inductive Family where
  | gamma | arm | a | b | outer
  deriving DecidableEq

def family : Turn → Family
  | .armLive => .gamma
  | .arm₁ | .arm₂ => .arm
  | .a₁ | .a₂ => .a
  | .b₁ | .b₂ => .b
  | .outerA | .outerB => .outer

private def bound (turn : Turn) : Int :=
  match family turn with
  | .gamma => 4
  | .arm | .a => 2
  | .b => -2
  | .outer => 0

private theorem coefficient_le (k : ABBOrder) (turn : Turn) (e : Label × Label)
    (hk : k = .tThird ∨ k = .thirdT) (he : e ∈ permitted turn) :
    coefficient k false turn e + coefficient k true turn e ≤ bound turn := by
  obtain ⟨u,v⟩ := e
  suffices h : ∀ x y : Label, (x,y) ∈ permitted turn →
      coefficient k false turn (x,y) + coefficient k true turn (x,y) ≤ bound turn from h u v he
  rcases hk with rfl | rfl <;> cases turn <;> decide +kernel

structure Fragment where
  turn : Turn
  ends : Label × Label
  endpoints : ends ∈ permitted turn
  weight : ℝ
  nonneg : 0 ≤ weight

noncomputable def deficit (k : ABBOrder) (third : Bool) : List Fragment → ℝ
  | [] => 0
  | e :: es => e.weight * (coefficient k third e.turn e.ends : ℝ) + deficit k third es

noncomputable def mass (group : Family) : List Fragment → ℝ
  | [] => 0
  | e :: es => (if family e.turn = group then e.weight else 0) + mass group es

private theorem joint_bound (k : ABBOrder) (hk : k = .tThird ∨ k = .thirdT) (es : List Fragment) :
    deficit k false es + deficit k true es ≤
      4 * mass .gamma es + 2 * mass .arm es + 2 * mass .a es - 2 * mass .b es := by
  induction es with
  | nil => simp [deficit, mass]
  | cons e es ih =>
    have hi := coefficient_le k e.turn e.ends hk e.endpoints
    have hr : (coefficient k false e.turn e.ends : ℝ) + (coefficient k true e.turn e.ends : ℝ)
        ≤ (bound e.turn : ℝ) := by exact_mod_cast hi
    have hw := mul_le_mul_of_nonneg_left hr e.nonneg
    simp only [mul_add] at hw
    simp only [deficit, mass]
    cases h : family e.turn <;> simp [bound, h] at hw ⊢ <;> linarith only [hw, ih]

/-- Conservation of the real true arm, live A and live B traffic; both
physical nonlive blockers require deficit at least two on this one stock. -/
structure SkewStock (k : ABBOrder) where
  fragments : List Fragment
  arm : mass .gamma fragments + mass .arm fragments = 1
  liveA : mass .gamma fragments + mass .a fragments = 1/2
  liveB : mass .b fragments = 1/2
  second : 2 ≤ deficit k false fragments
  third : 2 ≤ deficit k true fragments

theorem no_live_abb (F : Pins → Int) (h : Exterior F) (k : ABBOrder) (x y : Label)
    (hp : F ⟨2, k.types.fst, k.types.fst⟩ ≤ -2)
    (hq : F ⟨k.types.snd, 2, k.types.snd⟩ ≤ -2)
    (hr : F ⟨k.types.thd, k.types.thd, 2⟩ ≤ -2)
    (hw : F ⟨1,x,y⟩ ≤ -2 - d 5 x - d 5 y) (S : SkewStock k) : False := by
  have hk := (surviving_abb F h k x y hp hq hr hw).1
  have hh := joint_bound k hk S.fragments
  linarith only [hh, S.arm, S.liveA, S.liveB, S.second, S.third]

/-- Physical graph comparison for the remaining profile, with independent
original blockers and the one real skew stock. -/
theorem no_live_abb_of_blockers {W : Type u} (G : DeletedStar W) (target : Int)
    (k : ABBOrder) (x y : Label) (bounds : G.GraphBounds target)
    (block : G.Blockers target k.types x y) (S : SkewStock k) : False := by
  obtain ⟨hp,hq,hr,hw⟩ := G.blocker_bounds target _ x y block
  exact no_live_abb _ (G.exterior_of_graph_bounds target bounds) k x y hp hq hr hw S

inductive LiveProfile where
  | aaaOrAab (ordered : Neighbor)
  | abb (ordered : ABBOrder)

def LiveProfile.nominations : LiveProfile → Pins
  | .aaaOrAab n => types n
  | .abb k => k.types

def LiveProfile.turnEvidence : LiveProfile → Prop
  | .aaaOrAab _ => True
  | .abb k => Nonempty (SkewStock k)

/-- All three possible profiles of the live neighbor are covered. The
original-star comparison, three split comparisons and the actual physical
blockers are common to the branches. Only ABB needs the skew traffic. -/
theorem no_physical_live_neighbor {W : Type u} (G : DeletedStar W) (target : Int)
    (p : LiveProfile) (x y : Label) (bounds : G.GraphBounds target)
    (block : G.Blockers target p.nominations x y) (skew : p.turnEvidence) : False := by
  cases p with
  | aaaOrAab n => exact G.no_live_neighbor_of_blockers target n x y bounds block
  | abb k => exact no_live_abb_of_blockers G target k x y bounds block (Classical.choice skew)

end Multiflow.LevelZero.SkewTurns
