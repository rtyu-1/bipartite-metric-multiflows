import Multiflow.Results.Unweighted.DoubleCliqueHiraiGeometry
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts

/-! Compare all simple terminal paths with the paths whose interiors avoid terminals.
Both path tables use the original graph's physical edge identifiers. -/
namespace Multiflow.DoubleClique.HiraiPaths
variable {n m : ℕ} {G : Network n m}

structure Path (G : Network n m) where
  src : Terminal n m
  dst : Terminal n m
  distinct : src ≠ dst
  steps : List (Fin G.nE × Fin G.nV)
  walksTo : G.WalksTo (G.terminal src) steps (G.terminal dst)
  simple : (G.terminal src :: steps.map Prod.snd).Nodup

abbrev Paths (G : Network n m) := List (Path G × ℝ)

def Path.uses (p : Path G) (e : Fin G.nE) : Bool := (p.steps.map Prod.fst).contains e

noncomputable def edgeLoad (F : Paths G) (e : Fin G.nE) : ℝ :=
  (F.map fun a => if a.1.uses e then a.2 else 0).sum

noncomputable def pathValue (μ : Terminal n m → Terminal n m → ℕ) (F : Paths G) : ℝ :=
  (F.map fun a => (μ a.1.src a.1.dst : ℝ) * a.2).sum

def Valid (c : Fin G.nE → ℕ) (F : Paths G) : Prop :=
  (∀ a ∈ F, 0 ≤ a.2) ∧ ∀ e, edgeLoad F e ≤ (c e : ℝ)

def Grid (k : ℕ) (F : Paths G) : Prop := ∀ a ∈ F, ∃ z : ℕ, (k : ℝ)*a.2 = (z : ℝ)

def cut (p : Path G) := Sewing.cutRoutes p.src p.dst p.steps p.walksTo p.simple

/-- The pieces retain their original weight and concatenate in the original order. -/
def cutStock (F : Paths G) : Stock G :=
  F.flatMap fun a => (cut a.1).val.map fun r => (r,a.2)

private theorem tagged_load (rs : List (Route G)) (a : ℝ) (e : Fin G.nE) :
    load (rs.map fun r => (r,a)) e = (((rs.flatMap Route.steps).map Prod.fst).count e : ℝ)*a := by
  induction rs with
  | nil => simp [load]
  | cons r rs ih =>
    change (if r.uses e then a else 0) + load (rs.map fun q => (q,a)) e = _
    rw [ih]
    simp only [List.flatMap_cons,List.map_append,List.count_append,Nat.cast_add,add_mul]
    congr 1
    rw [List.count_eq_of_nodup (edges_nodup _ r.walksTo r.simple)]
    by_cases he : e ∈ r.steps.map Prod.fst <;> simp [Route.uses,List.contains_iff_mem,he]

theorem cutStock_load (F : Paths G) (e : Fin G.nE) : load (cutStock F) e = edgeLoad F e := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    have append (A B : Stock G) : load (A++B) e = load A e + load B e := by simp [load]
    change load (((cut a.1).val.map fun r => (r,a.2)) ++ cutStock F) e =
      (if a.1.uses e then a.2 else 0) + edgeLoad F e
    rw [append,tagged_load,ih,(cut a.1).property.1,
      List.count_eq_of_nodup (edges_nodup _ a.1.walksTo a.1.simple)]
    by_cases he : e ∈ a.1.steps.map Prod.fst <;> simp [Path.uses,List.contains_iff_mem,he]

private theorem tagged_value (rs : List (Route G)) (a : ℝ) :
    value (rs.map fun r => (r,a)) = ((rs.map fun r => dist r.src r.dst).sum : ℝ)*a := by
  induction rs with
  | nil => simp [value]
  | cons r rs ih =>
    change (dist r.src r.dst : ℝ)*a + value (rs.map fun q => (q,a)) = _
    rw [ih]
    simp [add_mul]

theorem cutStock_value (F : Paths G) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    pathValue dist F ≤ value (cutStock F) := by
  induction F with
  | nil => exact le_rfl
  | cons a F ih =>
    have nn' : ∀ b ∈ F, 0 ≤ b.2 := fun b hb => nn b (List.mem_cons_of_mem _ hb)
    have pos := nn a List.mem_cons_self
    have append (A B : Stock G) : value (A++B) = value A + value B := by simp [value]
    change (dist a.1.src a.1.dst : ℝ)*a.2 + pathValue dist F ≤
      value (((cut a.1).val.map fun r => (r,a.2)) ++ cutStock F)
    rw [append,tagged_value]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast (cut a.1).property.2) pos)
      (ih nn')

private theorem cutStock_weights (F : Paths G) (P : ℝ → Prop) (h : ∀ a ∈ F, P a.2) :
    ∀ b ∈ cutStock F, P b.2 := by
  intro b hb
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact h a ha

theorem cutStock_valid {c : Fin G.nE → ℕ} {F : Paths G} (h : Valid c F) :
    Feasible G c (cutStock F) :=
  ⟨cutStock_weights F (0 ≤ ·) h.1,fun e => (cutStock_load F e).le.trans (h.2 e)⟩

theorem cutStock_grid {k : ℕ} {F : Paths G} (h : Grid k F) : OnGrid k (cutStock F) :=
  cutStock_weights F (fun w => ∃ z : ℕ, (k : ℝ)*w = z) h

def ofRoute (r : Route G) : Path G := ⟨r.src,r.dst,r.distinct,r.steps,r.walksTo,r.simple⟩

def includeStock (F : Stock G) : Paths G := F.map fun a => (ofRoute a.1,a.2)

private theorem include_load (F : Stock G) (e : Fin G.nE) : edgeLoad (includeStock F) e = load F e := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    change (if (ofRoute a.1).uses e then a.2 else 0) + edgeLoad (includeStock F) e = _ + _
    rw [ih]
    rfl

private theorem include_value (F : Stock G) : pathValue dist (includeStock F) = value F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    change _ + pathValue dist (includeStock F) = _ + value F
    rw [ih]
    rfl

noncomputable def smoothMetric (s t : Terminal n m) : ℕ :=
  (HiraiGeometry.graph n m).dist (.terminal s) (.terminal t)

private theorem smoothValue (hn : 0<n) (hm : 0<m) (F : Paths G) :
    pathValue smoothMetric F = 2 * pathValue dist F := by
  induction F with
  | nil => simp [pathValue]
  | cons a F ih =>
    change (smoothMetric a.1.src a.1.dst : ℝ)*a.2 + pathValue smoothMetric F =
      2*((dist a.1.src a.1.dst : ℝ)*a.2 + pathValue dist F)
    rw [show smoothMetric a.1.src a.1.dst = _ from HiraiGeometry.terminal_distance hn hm _ _,ih]
    push_cast
    ring

def SmoothOptimal (c : Fin G.nE → ℕ) (F : Paths G) : Prop :=
  Valid c F ∧ ∀ H : Paths G, Valid c H → pathValue smoothMetric H ≤ pathValue smoothMetric F

/-- Physical leg-length can be rescaled without changing the competitors
or the set of optimal multiflows. -/
noncomputable def scaledSmoothValue (leg : ℝ) (F : Paths G) : ℝ :=
  (F.map fun a => (leg * (smoothMetric a.1.src a.1.dst : ℝ)) * a.2).sum

theorem scaledSmoothValue_eq (leg : ℝ) (F : Paths G) :
    scaledSmoothValue leg F = leg * pathValue smoothMetric F := by
  induction F with
  | nil => simp [scaledSmoothValue,pathValue]
  | cons a F ih =>
    change (leg * (smoothMetric a.1.src a.1.dst : ℝ)) * a.2 + scaledSmoothValue leg F =
      leg * ((smoothMetric a.1.src a.1.dst : ℝ)*a.2 + pathValue smoothMetric F)
    rw [ih,mul_add,mul_assoc]

theorem smoothOptimal_iff_leg_length {c : Fin G.nE → ℕ} (F : Paths G) {leg : ℝ} (pos : 0<leg) :
    SmoothOptimal c F ↔ Valid c F ∧ ∀ H : Paths G, Valid c H →
      scaledSmoothValue leg H ≤ scaledSmoothValue leg F := by
  simp only [SmoothOptimal,scaledSmoothValue_eq,mul_le_mul_left pos]

def SmoothGrid (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Prop :=
  ∃ F : Paths G, SmoothOptimal c F ∧ Grid k F

/-- The same weighted optimum, with the same path weights, wins against
every simple path flow, including competitors whose paths visit internal terminals. -/
theorem smoothOptimal_of_optimal (hn : 0<n) (hm : 0<m) {c : Fin G.nE → ℕ} {F : Stock G}
    (best : Optimal G c F) : SmoothOptimal c (includeStock F) := by
  refine ⟨⟨?_,fun e => (include_load F e).le.trans (best.1.2 e)⟩,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact best.1.1 a ha
  · intro H h
    rw [smoothValue hn hm H,smoothValue hn hm (includeStock F),include_value]
    exact mul_le_mul_of_nonneg_left
      ((cutStock_value H h.1).trans (best.2 _ (cutStock_valid h))) (by norm_num)

theorem smoothGrid_of_gridOpt (hn : 0<n) (hm : 0<m) {c : Fin G.nE → ℕ} {k : ℕ}
    (opt : GridOpt G c k) : SmoothGrid G c k := by
  obtain ⟨F,best,grid⟩ := opt
  refine ⟨includeStock F,smoothOptimal_of_optimal hn hm best,?_⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact grid a ha

theorem smoothEuler_of_eulerBound (hn : 0<n) (hm : 0<m) {k : ℕ} (h : EulerBound n m k)
    (G : Network n m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c) : SmoothGrid G c k :=
  smoothGrid_of_gridOpt hn hm (h G c eu)

end Multiflow.DoubleClique.HiraiPaths
