import Multiflow.Existence.Splitting.MetricThreeSplitTurns
import Multiflow.Center.Configuration.DoubleCliqueCenterSplitCut
import Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths
import Multiflow.Existence.Splitting.SplitLossPhysical

/-! A physical path contributes to at most one of the six turns.
Its exterior segments are charged to the original edges they traverse. -/
namespace Multiflow.MetricThreeSplit
open DoubleClique DoubleClique.HiraiPaths DoubleClique.Island
open CenterSplit (Ports Outside decompose)
open Multiflow.SplitLoss.Physical (left right)
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {R : Reward (Terminal n m)}

structure Quote (P : Ports G) (R : Reward (Terminal n m)) where
  prices : ArmPrices R
  old : Fin G.nE → ℝ
  pos : ∀ e, 0 ≤ old e
  potential : Terminal n m → Fin G.nV → ℝ
  port : ∀ i t, prices.arm i t = potential t (P.neighbor i)
  root : ∀ t, potential t (G.terminal t) = 0
  pin : ∀ i j, R.pay i j ≤ potential i (G.terminal j)
  edge : ∀ i e u v, G.Joins e u v → potential i v - potential i u ≤ old e

abbrev Ticket (n m : ℕ) := Fin 6 × (Terminal n m × Terminal n m)

def toll (P : Ports G) (old : Fin G.nE → ℝ) (e : Fin G.nE) :=
  if e ∈ Set.range P.edge then 0 else old e

def exterior (P : Ports G) (old : Fin G.nE → ℝ) (p : Path G) :=
  ((p.steps.map Prod.fst).map (toll P old)).sum

def credit (f : ArmPrices R) : Option (Ticket n m) → ℝ
  | none => 0
  | some (k,t) => R.pay t.1 t.2 - arms f (left k) (right k) t

def Uses (t : Option (Ticket n m)) (u : Fin 4) : Bool :=
  match t with
  | none => false
  | some (k,_) => u == left k || u == right k

private theorem outside_cost (P : Ports G) (old : Fin G.nE → ℝ)
    (xs : PhysicalSteps G) (out : Outside P xs) :
    ((xs.map Prod.fst).map (toll P old)).sum = (xs.map (fun z => old z.1)).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact if_neg (out x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩))

private theorem slot : ∀ i j : Fin 4, i ≠ j →
    (∃ k : Fin 6, left k = i ∧ right k = j) ∨ (∃ k : Fin 6, left k = j ∧ right k = i) := by decide

def Invoice (P : Ports G) (R : Reward (Terminal n m)) (p : Path G) (t : Option (Ticket n m)) : Prop :=
  (∀ u, Uses t u = true → p.uses (P.edge u) = true) ∧
    ∀ q : Quote P R, R.pay p.src p.dst ≤ exterior P q.old p + credit q.prices t

theorem invoice_exists (P : Ports G) (R : Reward (Terminal n m))
    (all : ∀ e w, G.Joins e P.center w → e ∈ Set.range P.edge)
    (inner : ∀ t, G.terminal t ≠ P.center) (p : Path G) : ∃ t, Invoice P R p t := by
  rcases decompose P all p.steps p.walksTo p.simple (inner _) (inner _) with out | ⟨i,j,ne,⟨t⟩⟩
  · refine ⟨none,by simp [Uses],?_⟩
    intro q
    have bc := potential_bound q.old (q.potential p.src) (q.edge _) p.steps p.walksTo
    rw [q.root,sub_zero] at bc
    simpa only [exterior,outside_cost _ _ _ out,credit,add_zero] using (q.pin p.src p.dst).trans bc
  · have leg (u) (hu : u=i ∨ u=j) : p.uses (P.edge u) = true := by
      apply List.contains_iff_mem.mpr
      rw [t.list_eq]
      rcases hu with rfl|rfl <;> simp
    have pay (q : Quote P R) :
        q.prices.arm i p.src + q.prices.arm j p.dst ≤ exterior P q.old p := by
      have h₁ := potential_bound q.old (q.potential p.src) (q.edge _) t.head t.left
      have h₂ := potential_bound q.old (fun v => -q.potential p.dst v)
        (fun e u v inc => by simpa only [neg_sub_neg] using q.edge p.dst e v u inc.symm) t.tail t.right
      rw [q.root,sub_zero] at h₁
      dsimp only at h₂
      rw [q.root] at h₂
      simp only [neg_zero,zero_sub,neg_neg] at h₂
      unfold exterior
      rw [t.list_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
        outside_cost P q.old _ t.leftOutside,outside_cost P q.old _ t.rightOutside]
      have zi : toll P q.old (P.edge i) = 0 := if_pos ⟨i,rfl⟩
      have zj : toll P q.old (P.edge j) = 0 := if_pos ⟨j,rfl⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zi,zj,add_zero,q.port]
      exact add_le_add h₁ h₂
    rcases slot i j ne with ⟨k,ki,kj⟩ | ⟨k,kj,ki⟩
    · refine ⟨some (k,p.src,p.dst), ?_, ?_⟩
      · intro u hu
        exact leg u (by simpa [Uses,ki,kj] using hu)
      · intro q
        simp only [credit,arms,ki,kj]
        linarith only [pay q]
    · refine ⟨some (k,p.dst,p.src), ?_, ?_⟩
      · intro u hu
        exact leg u (by simpa [Uses,ki,kj,or_comm] using hu)
      · intro q
        simp only [credit,arms,ki,kj,R.symm p.dst p.src]
        linarith only [pay q]

end
end Multiflow.MetricThreeSplit
