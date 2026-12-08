import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridProjection

/-! Read a physical route and its last-exit counters from the same suffix
table. Every auxiliary route also records the work of cutting a candidate
path at its first terminal, before any private-leaf rows are discarded. -/
namespace Multiflow.DoubleClique.GridAuxRead
open GeneratorAssembly RawPaths LeakDecomposition
open private steps down_walk trueRoute base_physical from Multiflow.Existence.Reassembly.DoubleCliqueLeakProjection
open private keep from Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridProjection
open private FirstTerminal from Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts
open private cachedFirst from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
variable {n m : ℕ} {G : Network n m}

private def probes (cache : Vector (Option (Terminal n m)) G.nV) :
    List (Fin G.nE × Fin G.nV) → ℕ
  | [] => 0
  | z::zs => match cache[z.2.val] with
    | some _ => 1
    | none => probes cache zs + 1

private def prefixSize {xs : List (Fin G.nE × Fin G.nV)} : FirstTerminal G xs → ℕ
  | .missing _ => xs.length
  | .hit pre _ _ _ _ _ => pre.length+1

/-- The prefix ending at the first terminal includes exactly the vertices
whose owner slots the cutter probes. -/
theorem first_probes (cache : Vector (Option (Terminal n m)) G.nV)
    (ok : cache = OptimizedPricing.SparseNewton.Prepared.owners G)
    (xs : List (Fin G.nE × Fin G.nV)) :
    probes cache xs = prefixSize (cachedFirst cache ok xs) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨e,v⟩
    rw [cachedFirst]
    split
    · next t h => simp [probes,h,prefixSize]
    · next h =>
        simp only [probes,h]
        split
        · next clear hq => simpa [hq,prefixSize] using ih
        · next pre edge root rest split clear hq => simpa [hq,prefixSize] using ih

theorem candidate_length {tail head : LineFlow.E G → LineFlow.V G} {c : LineFlow.E G → ℕ}
    (p : LineFlow.SupportPath G tail head c) : p.path.edges.length ≤ G.nV := by
  have sz := p.path.simple.length_le_card
  simp only [List.length_cons,List.length_map,Fintype.card_fin] at sz
  omega

private def recover (q : Route (augment G)) (s t : Terminal n m)
    (a : q.src = .inl (finSumFinEquiv s)) (b : q.dst = .inl (finSumFinEquiv t)) :
    {p : Route G × ℕ // p.1 = (trueRoute q s t a b).val ∧
      p.2 ≤ G.nV+8*q.steps.length+8} := by
  let ys := steps G q.steps
  have walk : G.WalksTo (G.terminal s) ys (G.terminal t) := by
    simpa only [a,b,true_terminal,base_physical] using down_walk _ q.walksTo
  let state := Sewing.lastExitWithWork ys walk
  let original := (trueRoute q s t a b).val
  let path : Route G := ⟨s,t,original.distinct,state.1,original.walksTo,original.simple,original.interior⟩
  have length : ys.length ≤ q.steps.length := List.length_filterMap_le _ _
  have cost : state.2 ≤ 2*ys.length+1 := (Sewing.lastExitWithWork_spec ys walk).2
  exact ⟨(path,G.nV+state.2+6*q.steps.length+7),rfl,by dsimp only; omega⟩

private def read (q : Route (augment G)) : Option (Route G) × ℕ :=
  match a : q.src,b : q.dst with
  | .inl s,.inl t =>
    let ans := recover q (finSumFinEquiv.symm s) (finSumFinEquiv.symm t)
      (by simpa using a) (by simpa using b)
    (some ans.val.1,ans.val.2)
  | _,_ => (none,2)

private theorem read_spec (q : Route (augment G)) :
    (read q).1 = LeakProjection.read q ∧ (read q).2 ≤ G.nV+8*q.steps.length+8 := by
  unfold read
  split
  · next s t hs ht =>
      dsimp only
      refine ⟨?_,(recover ..).property.2⟩
      unfold LeakProjection.read
      split
      · next i j hi hj =>
          obtain rfl := Sum.inl.inj (hs.symm.trans hi)
          obtain rfl := Sum.inl.inj (ht.symm.trans hj)
          exact congrArg some (recover ..).property.1
      · simp_all
  · dsimp only
    constructor
    · unfold LeakProjection.read; split <;> simp_all
    · omega

/-- Packing directed edges into the uncut candidate costs at most two table
reads per vertex of its simple walk. The cached terminal test and constructing
its returned prefix cost at most three operations per emitted step. -/
def firstCharge (q : Route (augment G)) := 2*(augment G).nV+3*q.steps.length+4

def routeWork : Counts (augment G) → Counts G × ℕ
  | [] => ([],0)
  | (q,z)::qs =>
    let next := routeWork qs
    let projected := read q
    let charge := firstCharge q+projected.2+next.2
    match projected.1 with
    | none => (next.1,charge)
    | some r => ((r,z)::next.1,charge)

theorem routeWork_spec (rows : Counts (augment G)) :
    (routeWork rows).1 = rows.filterMap keep ∧
    (routeWork rows).2 ≤ rows.length*(5*G.nV+11*(G.nE+G.nV)+12) := by
  induction rows with
  | nil => simp [routeWork]
  | cons a rows ih =>
    rcases a with ⟨q,z⟩
    have size : q.steps.length ≤ G.nE+G.nV := by
      simpa using (edges_nodup _ q.walksTo q.simple).length_le_card
    have work := (read_spec q).2
    constructor
    · cases sel : (read q).1 with
      | none => simp [routeWork,sel,keep,(read_spec q).1.symm.trans sel,ih.1]
      | some r => simp [routeWork,sel,keep,(read_spec q).1.symm.trans sel,ih.1]
    · have step : firstCharge q+(read q).2 ≤ 5*G.nV+11*(G.nE+G.nV)+12 := by
        change 2*(G.nV+G.nV)+3*q.steps.length+4+_ ≤ _
        omega
      have accum := (Nat.add_le_add step ih.2).trans_eq (Nat.add_comm ..)
      cases sel : (read q).1 <;> simpa only [routeWork,sel,List.length_cons,Nat.succ_mul] using accum

end Multiflow.DoubleClique.GridAuxRead
