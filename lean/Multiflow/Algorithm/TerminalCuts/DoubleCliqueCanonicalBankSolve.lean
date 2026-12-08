import Multiflow.Algorithm.TerminalCuts.DoubleCliqueIsolatingRecovery
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
import Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
import Multiflow.Complexity.Arithmetic.DoubleCliqueUnitCopyRead

/-! Compute two Eulerian color-bank flows on the actual physical graph.
Shared capacity suffices to return feasible half-integral rows. The cached
parent value can test them on every input; isolating cuts guarantee acceptance. -/
namespace Karzanov.DoubleClique.Island.CanonicalBankSolve
open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing IsolatingCuts
open private redTag blueTag red_metric blue_metric from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
open private positive_color from Multiflow.Algorithm.TerminalCuts.DoubleCliqueIsolatingRecovery
open private liftRows lift_load lift_value from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports
variable {n m r : ℕ} {G : Network n m}

structure Bank (G : Network n m) (d : Fin G.nE→ℕ) (tag : Terminal n m→Terminal 2 r) where
  rows : Counts G
  fit : Feasible G d (interpret 1 rows)
  high : ∀ F : Stock G,Feasible G d F →
    (∀ z∈F,0<z.2 → tag z.1.src≠tag z.1.dst) → value F≤value (interpret 1 rows)

/-- Construct the copy tables, index and classify pooled endpoints,
and map all copied steps back to their original slots. -/
private def tableCharge (G : Network n m) (copyEdges : ℕ) :=
  32*(G.nV+n+m+G.nE+copyEdges+1)^2

private def bank (hr : 0<r) (d : Fin G.nE→ℕ) (eu : InnerEuler G d)
    (tag : Terminal n m→Terminal 2 r) (metric : ∀s t,tag s≠tag t → dist (tag s) (tag t)=dist s t) :
    Work (Bank G d tag) := by
  letI : NeZero r := ⟨hr.ne'⟩
  let P := Pooling.network G tag
  let Q := UnitCopyRead.graph P d
  let sol := IndexedSquare.solve Q (UnitCopyRead.innerEuler P d (Pooling.innerEuler G tag d eu))
  let merged := UnitCopyRead.mergeCopies P d sol.value.val
  let opt := UnitCopyRead.merge_opt P d sol.value.val sol.value.property
  let back := Pooling.readCountsWithWork G tag 1 merged
  have same : back.value=liftRows tag merged := by simpa [liftRows,back] using Pooling.readCountsWithWork_eq G tag 1 merged
  have fit : Feasible G d (interpret 1 back.value) := by
    rw [same]
    exact ⟨nonneg_interpret 1 _,fun e => (lift_load tag merged e).trans_le (opt.1.2 e)⟩
  refine ⟨⟨back.value,fit,?_⟩,sol.ops+back.ops+tableCharge G Q.nE⟩
  intro F feasible separated
  obtain ⟨H,nn,loads,val⟩ := Pooling.project_stock tag F feasible.1
    (fun z mem pos => ⟨separated z mem pos,metric _ _ (separated z mem pos)⟩)
  rw [same,lift_value tag metric,←val]
  exact opt.2 H ⟨nn,fun e => (loads e).trans (feasible.2 e)⟩

abbrev Cuts (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ) :=
  ∀ (t : Terminal n m) (X : Finset (Fin G.nV)), (∀s,G.terminal s∈X ↔ s=t) →
    2*degree G c (G.terminal t)≤IsolatingCuts.capacity G (d (terminalBlue t)) X

private def quota (c : Fin G.nE→ℕ) (b : Bool) (t : Terminal n m) :=
  if terminalBlue t=b then 2*degree G c (G.terminal t) else 0

private theorem bankQuota (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (shared : ∀e,d false e+d true e≤2*c e) (cuts : Cuts c d) (b : Bool) (tag : Terminal n m→Terminal 2 r)
    (distinct : ∀s t,s≠t → terminalBlue s=b → terminalBlue t=b → tag s≠tag t) (a : Bank G (d b) tag) :
    (∑ t,(quota c b t:ℝ))≤value (interpret 1 a.rows) := by
  obtain ⟨F,feas,bound⟩ := stock_of_cuts (pinned_minmax G hn hm) b (d b) (quota c b)
    (fun t off => by simp [quota,off]) (fun t hue X single => by simpa [quota,hue] using cuts t X single)
  apply bound.trans (a.high F feas ?_)
  intro z mem pos
  have inactive (t : Terminal n m) (off : terminalBlue t≠b) : degree G (d b) (G.terminal t)=0 := by
    have hz := (terminal_budget c d shared cuts t).2
    cases h : terminalBlue t <;> cases b <;> simp_all
  obtain ⟨s,t⟩ := positive_color (d b) inactive feas z mem pos
  exact distinct _ _ z.1.distinct s t

private theorem halve (R S : Counts G) :
    interpret 2 (R++S)=scale (1/2) (interpret 1 R++interpret 1 S) := by
  simp [interpret,scale,List.map_map,Function.comp_def,div_eq_mul_inv,mul_comm]

structure Candidate (G : Network n m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ) where
  rows : Counts G
  feasible : Feasible G c (interpret 2 rows)
  reward : ℕ
  score : reward=RawPaths.rewardUnits rows
  optimal_if : Cuts c d → Optimal G c (interpret 2 rows)

/-- Run both physical banks on any shared pair of Eulerian budgets. -/
def candidate (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) : Work (Candidate G c d) := by
  let R := bank hn (d false) (eu false) redTag red_metric
  let S := bank hm (d true) (eu true) blueTag blue_metric
  let rows := R.value.rows++S.value.rows
  let result := RawPaths.rewardUnits rows
  let A := interpret 1 R.value.rows
  let B := interpret 1 S.value.rows
  have both : Feasible G (doubleCapacity (G:=G) c) (A++B) := by
    refine ⟨fun z hz => (List.mem_append.mp hz).elim (R.value.fit.1 _) (S.value.fit.1 _),fun e => ?_⟩
    have cap : (d false e:ℝ)+d true e≤2*c e := by exact_mod_cast fit e
    simpa [load,A,B,doubleCapacity] using (add_le_add (R.value.fit.2 e) (S.value.fit.2 e)).trans cap
  have good : Feasible G c (interpret 2 rows) := (halve _ _).symm ▸ feasible_half both
  refine ⟨⟨rows,good,result,rfl,?_⟩,R.ops+S.ops+6*rows.length+1⟩
  intro cuts
  have rv := bankQuota hn hm c d fit cuts false redTag (fun s t ne hs ht => by
    cases s <;> cases t <;> simp_all [redTag,terminalBlue]) R.value
  have sv := bankQuota hn hm c d fit cuts true blueTag (fun s t ne hs ht => by
    cases s <;> cases t <;> simp_all [blueTag,terminalBlue]) S.value
  have total : 2*terminalCeiling G c≤value A+value B := by
    apply le_trans _ (add_le_add rv sv)
    apply le_of_eq
    rw [terminalCeiling,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => by cases h : terminalBlue t <;> simp [quota,h])
  refine ⟨good,fun J feas => (value_le_ceiling feas).trans ?_⟩
  change terminalCeiling G c≤value (interpret 2 (R.value.rows++S.value.rows))
  rw [halve,value_scale]
  have sum : value (A++B)=value A+value B := by simp [value]
  change terminalCeiling G c≤(1/2)*value (A++B)
  rw [sum]
  linarith

namespace Candidate
variable {c : Fin G.nE→ℕ} {d : Bool→Fin G.nE→ℕ} (a : Candidate G c d)

theorem reward_eq : (a.reward:ℝ)=2*value (interpret 2 a.rows) := by
  rw [a.score,RawPaths.value_interpret]
  norm_num
  ring

/-- A certified cached value tests the emitted rows without solving for
a witness of the isolating-cut condition. -/
def accept (base : ℕ) (cost : ∀ J,Feasible G c J → 2*value J≤base) : Option (ForkGridPhase.Answer G c 2) :=
  if hit : a.reward=base then some ⟨a.rows,a.feasible,fun J feas => by
    have fee := cost J feas
    rw [←hit,a.reward_eq] at fee
    linarith⟩
  else none

theorem accepts_of_cut (cuts : Cuts c d) (base : ℕ)
    (price : ∀J,Optimal G c J → (base:ℝ)=2*value J)
    (upper : ∀ J,Feasible G c J → 2*value J≤base) : (a.accept base upper).isSome := by
  have eq : a.reward=base := by exact_mod_cast a.reward_eq.trans (price _ (a.optimal_if cuts)).symm
  simp [accept,eq]

end Candidate

def solve (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) (cuts : Cuts c d) :
    ForkGridPhase.Answer G c 2 :=
  let a := (candidate hn hm c d fit eu).value
  ⟨a.rows,a.optimal_if cuts⟩

end Karzanov.DoubleClique.Island.CanonicalBankSolve
