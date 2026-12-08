import Multiflow.Results.Counterexamples.VanetikFlowNetwork
import Multiflow.Existence.InternalEdges.DoubleCliqueCutParity
import Multiflow.Results.Unweighted.DoubleCliqueHiraiGeometry

/-! The three minimum cuts in the seven-edge example for Vanetik's Claim 3.2.
All capacities are counted on physical edges, including both parallel edges. -/
namespace Multiflow.DoubleClique.Vanetik

variable {n m : ℕ}

local instance : NeZero graph.nV := ⟨by decide⟩
local instance : NeZero graph.nE := ⟨by decide⟩

/-- A shore separates exactly the indicated terminals from the other terminals. -/
def Isolates (G : Network n m) (T : Finset (Terminal n m)) (U : Finset (Fin G.nV)) : Prop :=
  ∀ t, G.terminal t ∈ U ↔ t ∈ T

noncomputable def lambda (G : Network n m) (c : Fin G.nE → ℕ) (T : Finset (Terminal n m)) : ℕ :=
  sInf {k | ∃ U, Isolates G T U ∧ CutParity.cut G c U = k}

/-- Certify a minimum by an attaining shore and a lower bound for all shores. -/
theorem lambda_eq_of_shores {G : Network n m} {c : Fin G.nE → ℕ} {T : Finset (Terminal n m)} {k : ℕ}
    (attained : ∃ U, Isolates G T U ∧ CutParity.cut G c U = k)
    (lower : ∀ U, Isolates G T U → k ≤ CutParity.cut G c U) : lambda G c T = k := by
  apply IsLeast.csInf_eq
  exact ⟨attained, fun _ ⟨U, h, eq⟩ => eq ▸ lower U h⟩

private theorem vertices : ∀ v : Fin graph.nV, v = 6 ∨ ∃ t, graph.terminal t = v := by decide

private theorem center_ne : ∀ t, (6 : Fin graph.nV) ≠ graph.terminal t := by decide

private theorem terminal_mem (T : Finset (Terminal 3 3)) (t : Terminal 3 3) :
    graph.terminal t ∈ T.image graph.terminal ↔ t ∈ T :=
  by
    constructor
    · intro h
      obtain ⟨u, hu, eq⟩ := Finset.mem_image.mp h
      exact graph.terminal_injective eq ▸ hu
    · exact Finset.mem_image_of_mem _

/-- The central vertex is the sole free choice in a separating shore. -/
private theorem shore_cases {T : Finset (Terminal 3 3)} {U : Finset (Fin graph.nV)}
    (h : Isolates graph T U) :
    U = T.image graph.terminal ∨ U = insert 6 (T.image graph.terminal) := by
  have outside : (6 : Fin graph.nV) ∉ T.image graph.terminal := by
    rintro mem
    obtain ⟨t, _, eq⟩ := Finset.mem_image.mp mem
    exact center_ne t eq.symm
  by_cases center : (6 : Fin graph.nV) ∈ U
  · right
    ext v
    rcases vertices v with rfl | ⟨t, rfl⟩
    · simp [center]
    · simp only [Finset.mem_insert, (center_ne t).symm, false_or, h t, terminal_mem]
  · left
    ext v
    rcases vertices v with rfl | ⟨t, rfl⟩
    · simp [center, outside]
    · exact (h t).trans (terminal_mem T t).symm

private theorem lambda_two_shores (T : Finset (Terminal 3 3)) :
    lambda graph capacity T =
      min (CutParity.cut graph capacity (T.image graph.terminal))
        (CutParity.cut graph capacity (insert 6 (T.image graph.terminal))) := by
  have without : Isolates graph T (T.image graph.terminal) := terminal_mem T
  have withCenter : Isolates graph T (insert 6 (T.image graph.terminal)) := by
    intro t
    simp only [Finset.mem_insert, (center_ne t).symm, false_or, terminal_mem]
  apply lambda_eq_of_shores
  · by_cases le : CutParity.cut graph capacity (T.image graph.terminal) ≤
        CutParity.cut graph capacity (insert 6 (T.image graph.terminal))
    · exact ⟨_, without, (min_eq_left le).symm⟩
    · exact ⟨_, withCenter, (min_eq_right (le_of_not_ge le)).symm⟩
  · intro U h
    rcases shore_cases h with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem three_cuts :
    lambda graph capacity {a1} = 2 ∧ lambda graph capacity {b1} = 1 ∧
      lambda graph capacity {a1,b1} = 1 := by
  simp only [lambda_two_shores]
  decide

theorem pair_maximal :
    SameColourPacking.MaximalStable (↑({a1,b1} : Finset (Terminal 3 3)) : Set (Terminal 3 3)) := by
  apply (SameColourPacking.maximalStable_iff (by decide) (by decide) _).2
  refine ⟨0, 0, ?_⟩
  ext t
  simp [SameColourPacking.crossPair]

/-- Two distinct intersecting clutter members meet in a singleton. Three
pairwise intersecting members satisfy the K condition. -/
theorem clutter_conditions (hn : 0 < n) (hm : 0 < m) :
    (∀ {A B : Set (Terminal n m)}, SameColourPacking.MaximalStable A →
      SameColourPacking.MaximalStable B → A ≠ B → (A ∩ B).Nonempty →
      ∃ t, A ∩ B = {t}) ∧
    (∀ {A B C : Set (Terminal n m)}, SameColourPacking.MaximalStable A →
      SameColourPacking.MaximalStable B → SameColourPacking.MaximalStable C →
      A ≠ B → B ≠ C → A ≠ C →
      (A ∩ B).Nonempty → (B ∩ C).Nonempty → (A ∩ C).Nonempty →
      A ∩ B = B ∩ C ∧ B ∩ C = C ∩ A) :=
  ⟨fun ha hb ne hit => HiraiGeometry.intersection_singleton hn hm ha hb ne hit,
   fun ha hb hc ab bc ac x y z => SameColourPacking.propertyP hn hm ha hb hc ab bc ac x y z⟩

/-- Each terminal is separated from every other by a member of the clutter. -/
def SimpleClutter (n m : ℕ) : Prop :=
  ∀ s t : Terminal n m, s ≠ t → ∃ A : Set (Terminal n m),
    SameColourPacking.MaximalStable A ∧ s ∈ A ∧ t ∉ A

theorem simple_clutter (hn : 2 ≤ n) (hm : 2 ≤ m) : SimpleClutter n m := by
  intro s t ne
  obtain ⟨A, B, ha, hb, _, meet⟩ := HiraiGeometry.terminal_is_intersection hn hm s
  have hs : s ∈ A ∩ B := meet.symm ▸ Set.mem_singleton s
  by_cases ht : t ∈ A
  · refine ⟨B, hb, hs.2, fun h => ?_⟩
    have mem : t ∈ A ∩ B := ⟨ht, h⟩
    rw [meet, Set.mem_singleton_iff] at mem
    exact ne mem.symm
  · exact ⟨A, ha, hs.1, ht⟩

/-- Atom of the partition by membership in all maximal stable sets. -/
def terminalAtom (s : Terminal n m) : Set (Terminal n m) :=
  {t | ∀ A : Set (Terminal n m), SameColourPacking.MaximalStable A → (t ∈ A ↔ s ∈ A)}

theorem terminalAtom_eq_singleton (hn : 2 ≤ n) (hm : 2 ≤ m) (s : Terminal n m) :
    terminalAtom s = {s} := by
  ext t
  rw [Set.mem_singleton_iff]
  constructor
  · intro pattern
    by_contra ne
    obtain ⟨A, maximal, mem, absent⟩ := simple_clutter hn hm s t (Ne.symm ne)
    exact absent ((pattern A maximal).mpr mem)
  · rintro rfl
    exact fun _ _ => Iff.rfl

theorem central_degree : degree graph capacity 6 = 4 := by decide

theorem inner_euler : InnerEuler graph capacity := by
  intro v ordinary
  rcases vertices v with rfl | ⟨t, rfl⟩
  · rw [central_degree]
    decide
  · exact False.elim (ordinary t rfl)

/-- Every supply edge joining demand terminals is a cross-group edge. -/
theorem supply_demand_disjoint : ∀ (e : Fin graph.nE) (s t : Terminal 3 3),
    graph.Joins e (graph.terminal s) (graph.terminal t) → dist s t = 1 := by
  unfold Network.Joins
  decide

/-- Explicit walks from the centre to every vertex witness supply connectivity. -/
theorem connected_to_center : ∀ v : Fin graph.nV, ∃ steps, graph.WalksTo 6 steps v := by
  intro v
  change Fin 7 at v
  fin_cases v
  · exact ⟨[(0,0)], by simp only [Network.WalksTo, Network.Joins]; decide⟩
  · exact ⟨[(3,4),(4,1)], by simp only [Network.WalksTo, Network.Joins]; decide⟩
  · exact ⟨[(3,4),(4,1),(5,5),(6,2)], by simp only [Network.WalksTo, Network.Joins]; decide⟩
  · exact ⟨[(2,3)], by simp only [Network.WalksTo, Network.Joins]; decide⟩
  · exact ⟨[(3,4)], by simp only [Network.WalksTo, Network.Joins]; decide⟩
  · exact ⟨[(3,4),(4,1),(5,5)], by simp only [Network.WalksTo, Network.Joins]; decide⟩
  · exact ⟨[], rfl⟩

end Multiflow.DoubleClique.Vanetik
