import Multiflow.Center.Configuration.DoubleCliqueCenterSplitCut
import Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
import Multiflow.Existence.Splitting.SplitLossPhysical

/-! An invoice for a physical route through a four-port vertex, applicable
to every child potential. Transit and bypass routes can have different
terminal rewards. -/
namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
open SplitMetric
open Multiflow.SplitLoss.Physical (left right)
variable {n m : ℕ} {G : Network n m}

abbrev Ticket (n m : ℕ) := Fin 6 × (Site n m × Site n m)

def toll (P : Ports G) (f : Fin G.nV → Site n m) (e : Fin G.nE) : ℝ :=
  if e ∈ Set.range P.edge then 0 else d (f (G.edge e).1) (f (G.edge e).2)

def exteriorLength (P : Ports G) (f : Fin G.nV → Site n m) (p : Route G) :=
  ((p.steps.map Prod.fst).map (toll P f)).sum

def credit (f : Labels n m) : Option (Ticket n m) → ℝ
  | none => 0
  | some (k,t) => d t.1 t.2 - arms f (left k) (right k) t

private theorem outside_cost (P : Ports G) (f : Fin G.nV → Site n m)
    (xs : PhysicalSteps G) (out : Outside P xs) :
    ((xs.map Prod.fst).map (toll P f)).sum =
      (xs.map (fun z => d (f (G.edge z.1).1) (f (G.edge z.1).2))).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact if_neg (out x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩))

private theorem walk_bound (f : Fin G.nV → Site n m) (xs : PhysicalSteps G) {s t}
    (walk : G.WalksTo s xs t) : d (f s) (f t) ≤
      (xs.map (fun z => d (f (G.edge z.1).1) (f (G.edge z.1).2))).sum := by
  have h := distance_le_siteCost f xs walk
  unfold d
  unfold siteCost at h
  have cast (ys : PhysicalSteps G) :
      (((ys.map fun z => siteDist (f (G.edge z.1).1) (f (G.edge z.1).2)).sum : ℕ) : ℝ) =
      (ys.map fun z => (siteDist (f (G.edge z.1).1) (f (G.edge z.1).2) : ℝ)).sum := by
    induction ys with
    | nil => simp
    | cons z ys ih => simp [ih]
  rw [← cast]
  exact_mod_cast h

private theorem slot : ∀ i j : Fin 4, i ≠ j →
    (∃ k : Fin 6, left k = i ∧ right k = j) ∨ (∃ k : Fin 6, left k = j ∧ right k = i) := by decide

def Uses (t : Option (Ticket n m)) (u : Fin 4) : Bool :=
  match t with
  | none => false
  | some (k,_) => u == left k || u == right k

/-- The slot of one path and the physical edge and length assertions it
satisfies simultaneously for every pinned map. -/
def Invoice (P : Ports G) (p : Route G) (t : Option (Ticket n m)) : Prop :=
  (∀ u, Uses t u = true → p.uses (P.edge u) = true) ∧
  (∀ f, (∀ t, f (G.terminal t) = natural t) → 2*(dist p.src p.dst : ℝ) ≤ exteriorLength P f p + credit (fun i => f (P.neighbor i)) t)

theorem invoice_exists (P : Ports G)
    (all : ∀ e w, G.Joins e P.center w → e ∈ Set.range P.edge)
    (inner : ∀ t, G.terminal t ≠ P.center) (p : Route G) : ∃ t, Invoice P p t := by
  let a := natural p.src
  let b := natural p.dst
  rcases decompose P all p.steps p.walksTo p.simple (inner _) (inner _) with out | ⟨i,j,ne,⟨t⟩⟩
  · refine ⟨none,by simp [Uses],?_⟩
    intro f pin
    have bc := walk_bound f p.steps p.walksTo
    change d (f (G.terminal p.src)) (f (G.terminal p.dst)) ≤ _ at bc
    rw [pin,pin] at bc
    simp only [d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] at bc
    simpa only [exteriorLength,outside_cost _ _ _ out,credit,add_zero,d] using bc
  · have leg (u) (hu : u=i ∨ u=j) : p.uses (P.edge u) = true := by
      apply List.contains_iff_mem.mpr
      rw [t.list_eq]
      rcases hu with rfl|rfl <;> simp
    have pay (f : Fin G.nV → Site n m) (pin : (∀ t, f (G.terminal t) = natural t)) :
        d a (f (P.neighbor i))+d b (f (P.neighbor j)) ≤ exteriorLength P f p := by
      have h₁ := walk_bound f t.head t.left
      have h₂ := walk_bound f t.tail t.right
      change d (f (G.terminal p.src)) (f (P.neighbor i)) ≤ _ at h₁
      change d (f (P.neighbor j)) (f (G.terminal p.dst)) ≤ _ at h₂
      rw [show f (G.terminal p.src) = a from pin _] at h₁
      rw [show f (G.terminal p.dst) = b from pin _] at h₂
      have symm : d b (f (P.neighbor j)) = d (f (P.neighbor j)) b := by unfold d; rw [siteDist_symm]
      unfold exteriorLength
      rw [t.list_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
        outside_cost P f _ t.leftOutside,outside_cost P f _ t.rightOutside]
      have zi : toll P f (P.edge i) = 0 := if_pos ⟨i,rfl⟩
      have zj : toll P f (P.edge j) = 0 := if_pos ⟨j,rfl⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zi,zj,add_zero,symm]
      linarith only [h₁,h₂]
    have ab : d a b = 2*(dist p.src p.dst : ℝ) := by
      simp only [a,b,d,natural_distance,Nat.cast_mul,Nat.cast_ofNat]
    rcases slot i j ne with ⟨k,ki,kj⟩ | ⟨k,kj,ki⟩
    · refine ⟨some (k,a,b), ?_, ?_⟩
      · intro u hu
        exact leg u (by simpa [Uses,ki,kj] using hu)
      · intro f pin
        simp only [credit,arms,ki,kj,ab]
        linarith only [pay f pin]
    · refine ⟨some (k,b,a), ?_, ?_⟩
      · intro u hu
        exact leg u (by simpa [Uses,ki,kj,or_comm] using hu)
      · intro f pin
        have ba : d b a = 2*(dist p.src p.dst : ℝ) := by rw [show d b a=d a b by unfold d; rw [siteDist_symm],ab]
        simp only [credit,arms,ki,kj,ba]
        linarith only [pay f pin]

end
end Multiflow.DoubleClique.Island.CenterSplit
