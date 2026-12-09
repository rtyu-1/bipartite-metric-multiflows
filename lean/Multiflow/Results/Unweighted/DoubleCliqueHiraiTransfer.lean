import Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedPacking

/-! The even-denominator fractionality implication of Hirai's Theorem 7.5(1),
specialized to two cliques. The literature input remains an explicit hypothesis. -/
namespace Multiflow.DoubleClique.HiraiPaths
variable {n m : ℕ} {G : Network n m}

def commodity (s t : Terminal n m) : ℕ := if dist s t = 2 then 1 else 0

def IndicatorGrid (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Prop :=
  ∃ F : Paths G, Valid c F ∧ (∀ H : Paths G, Valid c H → pathValue commodity H ≤ pathValue commodity F) ∧ Grid k F

private def asSame (p : Path G) (h : dist p.src p.dst = 2) : SameColourPacking.Path G :=
  ⟨p.src,p.dst,p.distinct,h,p.steps,p.walksTo,p.simple⟩

/-- Discard exactly the zero-reward (cross-clique) rows. -/
def project : Paths G → SameColourPacking.Packing G
  | [] => []
  | a::F => if h : dist a.1.src a.1.dst = 2 then (asSame a.1 h,a.2)::project F else project F

theorem project_mass (F : Paths G) : SameColourPacking.mass (project F) = pathValue commodity F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    by_cases h : dist a.1.src a.1.dst = 2
    · rw [project,dif_pos h]
      change a.2 + SameColourPacking.mass (project F) = _*a.2 + pathValue commodity F
      simp [commodity,h,ih]
    · rw [project,dif_neg h,ih]
      change _ = (commodity a.1.src a.1.dst : ℝ)*a.2 + pathValue commodity F
      simp [commodity,h]

theorem project_load (F : Paths G) (nn : ∀ a ∈ F, 0 ≤ a.2) (e : Fin G.nE) :
    SameColourPacking.edgeLoad (project F) e ≤ edgeLoad F e := by
  induction F with
  | nil => exact le_rfl
  | cons a F ih =>
    have tail := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
    change _ ≤ (if a.1.uses e then a.2 else 0) + edgeLoad F e
    by_cases h : dist a.1.src a.1.dst = 2
    · rw [project,dif_pos h]
      change (if a.1.uses e then a.2 else 0) + SameColourPacking.edgeLoad (project F) e ≤ _
      exact add_le_add_left tail _
    · rw [project,dif_neg h]
      have nonneg : 0 ≤ (if a.1.uses e then a.2 else 0) := by
        split <;> first | exact nn a List.mem_cons_self | exact le_rfl
      exact tail.trans (le_add_of_nonneg_left nonneg)

private theorem project_weights (F : Paths G) (P : ℝ → Prop) (h : ∀ a ∈ F, P a.2) :
    ∀ b ∈ project F, P b.2 := by
  induction F with
  | nil => simp [project]
  | cons a F ih =>
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    intro b hb
    by_cases pass : dist a.1.src a.1.dst = 2
    · rw [project,dif_pos pass] at hb
      rcases List.mem_cons.mp hb with rfl | ht
      · exact h a List.mem_cons_self
      · exact tail _ ht
    · rw [project,dif_neg pass] at hb
      exact tail _ hb

private def ofSame (p : SameColourPacking.Path G) : Path G :=
  ⟨p.src,p.dst,p.distinct,p.steps,p.walksTo,p.simple⟩

private def includeSame (F : SameColourPacking.Packing G) : Paths G := F.map fun a => (ofSame a.1,a.2)

private theorem same_value (F : SameColourPacking.Packing G) :
    pathValue commodity (includeSame F) = SameColourPacking.mass F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    change (commodity a.1.src a.1.dst : ℝ)*a.2 + pathValue commodity (includeSame F) =
      a.2 + SameColourPacking.mass F
    simp [commodity,a.1.same,ih]

private theorem same_load (F : SameColourPacking.Packing G) (e : Fin G.nE) :
    edgeLoad (includeSame F) e = SameColourPacking.edgeLoad F e := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    change (if a.1.uses e then a.2 else 0) + edgeLoad (includeSame F) e = _ + _
    rw [ih]
    rfl

theorem gridMaximum_of_indicator {k : ℕ} {c : Fin G.nE → ℕ} (input : IndicatorGrid G c k) :
    SameColourPacking.GridMaximum G c k := by
  obtain ⟨F,valid,best,grid⟩ := input
  refine ⟨project F,⟨project_weights F (0 ≤ ·) valid.1,
    fun e => (project_load F valid.1 e).trans (valid.2 e)⟩,?_,
    project_weights F (fun w => ∃ z : ℕ, (k : ℝ)*w=z) grid⟩
  intro H h
  have hv : Valid c (includeSame H) := by
    refine ⟨?_,fun e => (same_load H e).le.trans (h.2 e)⟩
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact h.1 z hz
  rw [project_mass,←same_value H]
  exact best _ hv

/-- Each demand terminal has a neighbour in its own clique. -/
def NoIsolated (n m : ℕ) : Prop :=
  ∀ s : Terminal n m, ∃ t, commodity s t = 1

theorem noIsolated_of_two (hn : 2 ≤ n) (hm : 2 ≤ m) : NoIsolated n m := by
  have other {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : ∃ j, i ≠ j := by
    let zero : Fin r := ⟨0,by omega⟩
    let one : Fin r := ⟨1,by omega⟩
    by_cases eq : i=zero
    · refine ⟨one,?_⟩
      intro same
      have h := congrArg Fin.val (eq.symm.trans same)
      simp [zero,one] at h
    · exact ⟨zero,eq⟩
  rintro (i|i)
  · obtain ⟨j,ne⟩ := other hn i
    exact ⟨.inl j,by simp [commodity,dist,ne]⟩
  · obtain ⟨j,ne⟩ := other hm i
    exact ⟨.inr j,by simp [commodity,dist,ne]⟩

/-- Hirai's property P for this demand graph. -/
def PropertyP (n m : ℕ) : Prop :=
  ∀ {A B C : Set (Terminal n m)}, SameColourPacking.MaximalStable A →
    SameColourPacking.MaximalStable B → SameColourPacking.MaximalStable C →
    A ≠ B → B ≠ C → A ≠ C → (A ∩ B).Nonempty → (B ∩ C).Nonempty → (A ∩ C).Nonempty →
    A ∩ B = B ∩ C ∧ B ∩ C = C ∩ A

/-- The even case of Theorem 7.5 for the two-clique family in the paper.
The premise about the smooth metric quantifies over all inner-Eulerian
instances before any instance of the conclusion is selected. -/
def Hirai75Even : Prop :=
  ∀ n m k : ℕ, 3 ≤ n → 3 ≤ m → NoIsolated n m → PropertyP n m → 0 < k → Even k →
    (∀ (G : Network n m) (c : Fin G.nE → ℕ), InnerEuler G c → SmoothGrid G c k) →
    ∀ (G : Network n m) (c : Fin G.nE → ℕ), InnerEuler G c → IndicatorGrid G c k

theorem unweighted_spectrum_of_weighted_half (transfer : Hirai75Even) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (half : EulerBound n m 2) :
    ∀ k : ℕ, 0 < k → (SameColourPacking.Euler n m k ↔ 2 ∣ k) ∧
      (SameColourPacking.General n m k ↔ 4 ∣ k) := by
  apply (SameColourPacking.half_iff_spectrum hn hm).1
  have property : PropertyP n m := fun ha hb hc => SameColourPacking.propertyP (by omega) (by omega) ha hb hc
  have neighbor : NoIsolated n m := noIsolated_of_two (by omega) (by omega)
  have indicator := transfer n m 2 hn hm neighbor property (by decide) (by decide)
    (smoothEuler_of_eulerBound (by omega) (by omega) half)
  exact fun G c eu => gridMaximum_of_indicator (indicator G c eu)

end Multiflow.DoubleClique.HiraiPaths
