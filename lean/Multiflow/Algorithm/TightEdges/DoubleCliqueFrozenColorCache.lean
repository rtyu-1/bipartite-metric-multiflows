import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagColorPersistence
import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector

/-! A permanent cache entry for a failed physical positive-edge candidate.
It is enough to quantify over all rational grids: a released corner always
has an optimal physical stock on such a grid. -/
namespace Multiflow.DoubleClique.Island.FrozenColorCache
open CornerColorLedger EdgePriceQuery OptimizedPricing
open private fee from Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagColorPersistence
open private grid_max from Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagValue
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

def Frozen (c : Fin G.nE→ℕ) (j : Fin G.nE) : Prop :=
  ∀ k,0<k → ∀ F : Stock G,Optimal G c F → OnGrid k F →
    ∀ b,traffic F j (some b)=1/2

theorem of_candidate_miss (hn : 2≤n) (hm : 2≤m) (o : PersistentForkLoop.Output n m) (j : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph j) (one : o.capacity j=1) (eu : InnerEuler o.graph o.capacity)
    (core : ∀ f∈minimizers o.graph o.capacity,CoreSite (f.val (o.graph.edge j).1) ∧
      CoreSite (f.val (o.graph.edge j).2))
    (positive : 0<cutLength o.capacity j) (no : (PositiveTagSelector.candidate hn hm o j ord).value=none) :
    Frozen o.capacity j := by
  intro _ _ F opt _ b
  have halves := PositiveTagSelector.candidate_half hn hm o j ord one eu core positive no F opt
  cases b
  · exact halves.1
  · exact halves.2

/-- The same frozen certificate survives any passed edit on a different
edge, including an edge sharing a physical endpoint. -/
theorem after_tag (e j : Fin G.nE) (apart : j≠e) (unit : c j≤1) (old : Frozen c j)
    (ord : IsOrdinaryEdge G e) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (pass : UnitEdgeDecision.Pass c e red blue f r) :
    Frozen (G:=tagNetwork e red blue) (cornerCapacity c e r) (j.castAdd 4) := by
  intro k hk F opt grid b
  obtain ⟨A,best,gr,bound⟩ := lift hk c e ord one red blue f priced banks r pass F opt grid
  have lo (s : Bool) : 1/2 ≤ traffic F (j.castAdd 4) (some s) := by
    simpa only [old k hk A best gr s,fee,apart,false_and,if_false,Nat.cast_zero,add_zero] using bound j (some s)
  have high := opt.1.2 (j.castAdd 4)
  have all := tagColorLoad_add F (j.castAdd 4) (fun p => terminalBlue p.src)
  change traffic F (j.castAdd 4) (some false)+traffic F (j.castAdd 4) (some true)=_ at all
  simp only [cornerCapacity,Fin.addCases_left,apart,if_false] at high
  have cap : (c j:ℝ)≤1 := by exact_mod_cast unit
  have a := lo true
  have t := lo false
  cases b <;> linarith

/-- No bank label and no legal choice of color can pass a physical corner
test on a frozen unit, even if the edge's maximizing pin has changed. -/
theorem no_pass (hn : 0<n) (hm : 0<m) (e : Fin G.nE) (frozen : Frozen c e)
    (ord : IsOrdinaryEdge G e) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) : ¬UnitEdgeDecision.Pass c e red blue f r := by
  intro pass
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  obtain ⟨k,hk,F,fit,grid,ach⟩ := grid_max H hn hm d
  have best : Optimal H d F := ⟨fit,fun S hs => by
    have h := (BoundedQuery.physical_optimum hn hm d).2 S hs
    linarith⟩
  obtain ⟨A,opt,gr,bound⟩ := lift hk c e ord one red blue f priced banks r pass F best grid
  have half := frozen k hk A opt gr r
  have low := bound e (some r)
  have noFee : fee e (!r) (e,some r)=0 := by cases r <;> simp [fee]
  rw [half,noFee,Nat.cast_zero,add_zero] at low
  have cap := fit.2 (e.castAdd 4)
  simp [d,cornerCapacity,Fin.addCases_left] at cap
  have all := tagColorLoad_add F (e.castAdd 4) (fun p => terminalBlue p.src)
  have a := tagColorLoad_nonneg F fit.1 (e.castAdd 4) (fun p => terminalBlue p.src) false
  have b := tagColorLoad_nonneg F fit.1 (e.castAdd 4) (fun p => terminalBlue p.src) true
  change 1/2 ≤ tagColorLoad F (e.castAdd 4) (fun p => terminalBlue p.src) r at low
  cases r <;> linarith only [a,b,all,low,cap]

end Multiflow.DoubleClique.Island.FrozenColorCache
