import Multiflow.Model.Duality.GammaUncrossing
import Multiflow.Existence.Splitting.LevelZero
import Mathlib.Data.Nat.Find

/-! # Pinned minima on a physical deleted star

The three pins name distinct neighbors. `W` contains the rest of the
exterior, including the true terminal of the deleted star. The original
and the three split graphs share the entire exterior edge list.
-/
namespace Multiflow.LevelZero

open Multiflow.Gamma (Label SupplyEdge cost meet join meet_self join_self cost_inequality)

inductive Site (W : Type u) where
  | first | second | third | other (v : W)

/-- The true terminal attached to the deleted star has natural label 2. -/
structure DeletedStar (W : Type u) where
  edges : List (SupplyEdge (Site W))
  arm : W
  fixed : W → Option Label
  fixed_arm : fixed arm = some 2

namespace DeletedStar

variable {W : Type u} (G : DeletedStar W)

def assign (p : Pins) (f : W → Label) : Site W → Label
  | .first => p.fst
  | .second => p.snd
  | .third => p.thd
  | .other v => (G.fixed v).getD (f v)

def unitEdge {V : Type v} (a b : V) : SupplyEdge V := ⟨a, b, 1⟩

inductive Split where
  | first | second | third

def splitGraph (k : Split) : List (SupplyEdge (Site W)) :=
  let arm := Site.other G.arm
  match k with
  | .first => unitEdge arm .first :: unitEdge .second .third :: G.edges
  | .second => unitEdge arm .second :: unitEdge .third .first :: G.edges
  | .third => unitEdge arm .third :: unitEdge .first .second :: G.edges

/-- `none` is the deleted vertex, `some` embeds its exterior. -/
def originalGraph : List (SupplyEdge (Option (Site W))) :=
  unitEdge none (some (.other G.arm)) :: unitEdge none (some .first) ::
    unitEdge none (some .second) :: unitEdge none (some .third) ::
    G.edges.map fun e => ⟨some e.src, some e.dst, e.capacity⟩

def extend (p : Pins) (f : W → Label) (z : Label) : Option (Site W) → Label
  | none => z
  | some v => G.assign p f v

private theorem embedded_cost (p : Pins) (f : W → Label) (z : Label)
    (edges : List (SupplyEdge (Site W))) :
    cost (G.extend p f z) (edges.map fun e => ⟨some e.src, some e.dst, e.capacity⟩)
      = cost (G.assign p f) edges := by
  induction edges with
  | nil => rfl
  | cons e es ih => simp [cost, extend, ih]

private theorem original_decomposition (p : Pins) (f : W → Label) (z : Label) :
    (cost (G.extend p f z) G.originalGraph : Int) =
      d z 2 + d z p.fst + d z p.snd + d z p.thd + (cost (G.assign p f) G.edges : Int) := by
  simp only [originalGraph, cost, unitEdge, Nat.one_mul, embedded_cost, Int.natCast_add]
  simp [extend, assign, G.fixed_arm, d, Int.add_assoc]

private theorem split_decomposition (p : Pins) (f : W → Label) (k : Split) :
    (cost (G.assign p f) (G.splitGraph k) : Int) =
      (match k with
       | .first => d 2 p.fst + d p.snd p.thd
       | .second => d 2 p.snd + d p.thd p.fst
       | .third => d 2 p.thd + d p.fst p.snd) + (cost (G.assign p f) G.edges : Int) := by
  cases k <;> simp [splitGraph, unitEdge, cost, assign, G.fixed_arm, d, Int.add_assoc]

private theorem attained_some (p : Pins) : ∃ n, ∃ f : W → Label, cost (G.assign p f) G.edges = n :=
  ⟨_, fun _ => 0, rfl⟩

/-- Least actual exterior energy with these three prescribed labels. -/
noncomputable def minimum (p : Pins) : Nat := by
  classical
  exact Nat.find (G.attained_some p)

theorem minimum_attained (p : Pins) : ∃ f : W → Label, cost (G.assign p f) G.edges = G.minimum p := by
  classical
  exact Nat.find_spec (G.attained_some p)

theorem minimum_le (p : Pins) (f : W → Label) : G.minimum p ≤ cost (G.assign p f) G.edges := by
  classical
  exact Nat.find_min' (G.attained_some p) ⟨f, rfl⟩

noncomputable def price (target : Int) (p : Pins) : Int := (G.minimum p : Int) - target

private theorem assign_op (op : Label → Label → Label) (diag : ∀ l, op l l = l)
    (p q : Pins) (f g : W → Label) :
    G.assign (onPins op p q) (fun w => op (f w) (g w)) =
      fun v => op (G.assign p f v) (G.assign q g v) := by
  funext v
  cases v with
  | first | second | third => rfl
  | other w => cases h : G.fixed w <;> simp [assign, h, diag]

/-- Taking minima over all exterior assignments preserves the metric
inequality. Each output uses its own admissible assignment. -/
theorem price_combine (target : Int) (a b : Pins) :
    2 * G.price target (onPins meet a b) + G.price target (onPins join a b) +
      G.price target (onPins join b a) ≤ 2 * (G.price target a + G.price target b) := by
  obtain ⟨f, hf⟩ := G.minimum_attained a
  obtain ⟨g, hg⟩ := G.minimum_attained b
  have hu := cost_inequality (G.assign a f) (G.assign b g) G.edges
  have hm := G.minimum_le (onPins meet a b) (fun w => meet (f w) (g w))
  have hj := G.minimum_le (onPins join a b) (fun w => join (f w) (g w))
  have hk := G.minimum_le (onPins join b a) (fun w => join (g w) (f w))
  rw [G.assign_op meet meet_self] at hm
  rw [G.assign_op join join_self] at hj hk
  rw [hf, hg] at hu
  unfold price
  omega

/-- Original gap and split losses expressed using actual whole-graph
potentials. The center map may have zero original slack. -/
structure GraphBounds (target : Int) : Prop where
  original (p : Pins) (f : W → Label) (z : Label) :
    target + (if z = 0 ∧ p = ⟨0, 0, 0⟩ then 0 else 2) ≤
      (cost (G.extend p f z) G.originalGraph : Int)
  split (p : Pins) (f : W → Label) (k : Split) :
    target - 2 ≤ (cost (G.assign p f) (G.splitGraph k) : Int)

theorem exterior_of_graph_bounds (target : Int) (h : G.GraphBounds target) :
    Exterior (G.price target) := by
  constructor
  · intro p z
    obtain ⟨f, hf⟩ := G.minimum_attained p
    have ho := h.original p f z
    rw [G.original_decomposition, hf] at ho
    unfold starLower price
    omega
  · intro p
    obtain ⟨f, hf⟩ := G.minimum_attained p
    have hs := h.split p f .first
    rw [G.split_decomposition, hf] at hs
    dsimp only at hs
    unfold splitLower price
    omega
  · intro p
    obtain ⟨f, hf⟩ := G.minimum_attained p
    have hs := h.split p f .second
    rw [G.split_decomposition, hf] at hs
    dsimp only at hs
    unfold splitLower price
    omega
  · intro p
    obtain ⟨f, hf⟩ := G.minimum_attained p
    have hs := h.split p f .third
    rw [G.split_decomposition, hf] at hs
    dsimp only at hs
    unfold splitLower price
    omega
  · exact G.price_combine target

private theorem zero_split_charge : ∀ a : Label, d a a = 0 := by decide

private theorem cost_perm {V : Type v} (f : V → Label) {es ts : List (SupplyEdge V)}
    (h : es.Perm ts) : cost f es = cost f ts := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [cost, ih]
  | swap e g es => simp [cost, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Physical third blocker at the adjacent vertex `some .first`. Its four
edges are the true arm, the live edge to `none`, and the two ordinary
ports `q,w`. The residual list contains no edge incident to this vertex.
The permutation permits any ordering of edges in the full graph. -/
structure IncomingBlocker (target : Int) (x y : Label) where
  arm : W
  fixed_arm : G.fixed arm = some 1
  q : Site W
  w : Site W
  rest : List (SupplyEdge (Option (Site W)))
  exterior_only : ∀ e ∈ rest, e.src ≠ some .first ∧ e.dst ≠ some .first
  layout : G.originalGraph.Perm
    (unitEdge (some .first) (some (.other arm)) :: unitEdge none (some .first) ::
      unitEdge (some .first) (some q) :: unitEdge (some .first) (some w) :: rest)
  f : W → Label
  q_label : G.assign ⟨1, x, y⟩ f q = 5
  w_label : G.assign ⟨1, x, y⟩ f w = 1
  cost_le : (cost (G.extend ⟨1, x, y⟩ f 5) rest : Int) ≤ target - 2

/-- Restoring the adjoining vertex with label 1 adds exactly four to the
price. The same potential on the shared full graph supplies the transported
upper witness at the other end of the live edge. -/
theorem transport_blocker (target : Int) (x y : Label) (B : G.IncomingBlocker target x y) :
    (cost (G.extend ⟨1, x, y⟩ B.f 5) G.originalGraph : Int) ≤ target + 2 := by
  have hl := cost_perm (G.extend ⟨1, x, y⟩ B.f 5) B.layout
  have h₁ : Multiflow.Gamma.dist 1 1 = 0 := by decide
  have h₂ : Multiflow.Gamma.dist 1 5 = 2 := by decide
  have h₃ : Multiflow.Gamma.dist 5 1 = 2 := by decide
  have ha : G.assign ⟨1, x, y⟩ B.f (.other B.arm) = 1 := by simp [assign, B.fixed_arm]
  have hs : G.assign ⟨1, x, y⟩ B.f .first = 1 := rfl
  simp only [cost, unitEdge, Nat.one_mul, extend, ha, hs, B.q_label, B.w_label,
    h₁, h₂, h₃] at hl
  have := B.cost_le
  omega

/-- Actual blocker maps on the three split graphs, plus the slack-two
original map transported from the adjoining AAB site. The four assignments
are independent, but their exterior edge list and terminal pins coincide. -/
structure Blockers (target : Int) (u : Pins) (x y : Label) : Prop where
  first : ∃ f, (cost (G.assign ⟨2, u.fst, u.fst⟩ f) (G.splitGraph .first) : Int) ≤ target - 2
  second : ∃ f, (cost (G.assign ⟨u.snd, 2, u.snd⟩ f) (G.splitGraph .second) : Int) ≤ target - 2
  third : ∃ f, (cost (G.assign ⟨u.thd, u.thd, 2⟩ f) (G.splitGraph .third) : Int) ≤ target - 2
  incoming : Nonempty (G.IncomingBlocker target x y)

theorem blocker_bounds (target : Int) (u : Pins) (x y : Label)
    (block : G.Blockers target u x y) :
    G.price target ⟨2, u.fst, u.fst⟩ ≤ -2 ∧
    G.price target ⟨u.snd, 2, u.snd⟩ ≤ -2 ∧
    G.price target ⟨u.thd, u.thd, 2⟩ ≤ -2 ∧
    G.price target ⟨1,x,y⟩ ≤ -2 - d 5 x - d 5 y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := block.first
    rw [G.split_decomposition] at hf
    simp only [zero_split_charge, Int.zero_add] at hf
    have := G.minimum_le ⟨2, u.fst, u.fst⟩ f
    unfold price
    omega
  · obtain ⟨f, hf⟩ := block.second
    rw [G.split_decomposition] at hf
    simp only [zero_split_charge, Int.zero_add] at hf
    have := G.minimum_le ⟨u.snd, 2, u.snd⟩ f
    unfold price
    omega
  · obtain ⟨f, hf⟩ := block.third
    rw [G.split_decomposition] at hf
    simp only [zero_split_charge, Int.zero_add] at hf
    have := G.minimum_le ⟨u.thd, u.thd, 2⟩ f
    unfold price
    omega
  · obtain ⟨B⟩ := block.incoming
    have hf := G.transport_blocker target x y B
    rw [G.original_decomposition] at hf
    have ha : d 5 2 = 2 := by decide
    have hb : d 5 1 = 2 := by decide
    change d 5 2 + d 5 1 + d 5 x + d 5 y + _ ≤ _ at hf
    rw [ha, hb] at hf
    have := G.minimum_le ⟨1, x, y⟩ B.f
    unfold price
    omega

/-- Instantiation of the finite AAA/AAB exclusion on a physical graph. -/
theorem no_live_neighbor_of_blockers (target : Int) (t : Neighbor) (x y : Label)
    (bounds : G.GraphBounds target) (block : G.Blockers target (types t) x y) : False := by
  obtain ⟨hp,hq,hr,hw⟩ := G.blocker_bounds target _ x y block
  exact no_live_aaa_or_aab _ (G.exterior_of_graph_bounds target bounds) t x y hp hq hr hw

end DeletedStar
end Multiflow.LevelZero
