import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds

/-! Record the price queries issued by the warm fork scan. The list stops at
the first accepted pairing, even if more vertices are still pending. A trial
identifies the physical vertex, the fork read there and its tested pairing. -/
namespace Multiflow.DoubleClique.ForkPriceVisits

open Multiflow.AlgorithmArithmeticSparse
open Island Island.ForkValueScan Island.PersistentForkLoop Island.ForkPhaseWork
open GeneratorRootBits RecursiveInputRegisters
open private testWork probeWork scanWork from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

private def testedPairings {α : Type} (base : ℕ) (price : α → Work ℕ) (trial : Fin 3 → α) : List α :=
  if (price (trial 0)).value = base then [trial 0]
  else if (price (trial 1)).value = base then [trial 0, trial 1]
  else [trial 0, trial 1, trial 2]

private theorem prefix_accounts {α : Type} (base : ℕ) (price : α → Work ℕ) (trial : Fin 3 → α) :
    (testWork base (fun i => price (trial i))).value.2 = (testedPairings base price trial).length ∧
    (testWork base (fun i => price (trial i))).ops =
      ((testedPairings base price trial).map fun t => (price t).ops).sum := by
  by_cases a : (price (trial 0)).value = base <;>
    by_cases b : (price (trial 1)).value = base <;>
    simp [testWork, testedPairings, a, b, Nat.add_assoc]

private theorem first_passing {α : Type} (base : ℕ) (price : α → Work ℕ) (trial : Fin 3 → α) :
    ((testedPairings base price trial).find? fun t => decide ((price t).value = base)) =
      (testWork base (fun i => price (trial i))).value.1.map trial := by
  by_cases a : (price (trial 0)).value = base <;>
    by_cases b : (price (trial 1)).value = base <;>
    by_cases d : (price (trial 2)).value = base <;>
    simp [testWork, testedPairings, a, b, d]

/-- Run the backend on the graph and capacities produced by this pairing. -/
def priceOf (F : Backend n m) (trial : Hit G c) : Work ℕ :=
  F (queryGraph trial.split) (queryCapacity trial.split)

private def atVertex (F : Backend n m) (base : ℕ) (G : Network n m) (c : Fin G.nE → ℕ)
    (v : Fin G.nV) : List (Hit G c) :=
  match readFork G c v with
  | none => []
  | some D => testedPairings base (priceOf F) (fun i => ⟨v, D, i⟩)

private theorem atVertex_accounts (F : Backend n m) (base : ℕ) (G : Network n m)
    (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    (probeWork F base G c v).value.2 = (atVertex F base G c v).length ∧
    (probeWork F base G c v).ops =
      ((atVertex F base G c v).map fun t => (priceOf F t).ops).sum := by
  cases h : readFork G c v with
  | none => simp [atVertex, probeWork, h]
  | some D =>
    simp only [atVertex, probeWork, h]
    exact prefix_accounts base (priceOf F) (fun i => (⟨v,D,i⟩ : Hit G c))

private theorem atVertex_passing (F : Backend n m) (base : ℕ) (G : Network n m)
    (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    ((atVertex F base G c v).find? fun t => decide ((priceOf F t).value = base)) =
      (probeWork F base G c v).value.1 := by
  cases h : readFork G c v with
  | none => simp [atVertex, probeWork, h]
  | some D =>
    simp only [atVertex, probeWork, h]
    exact first_passing base (priceOf F) (fun i => (⟨v,D,i⟩ : Hit G c))

/-- Queries at consecutive vertices are concatenated only while the scan
keeps going. Vertices with no readable fork contribute an empty list. -/
def visits (F : Backend n m) (base : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) :
    List (Fin G.nV) → List (Hit G c)
  | [] => []
  | v :: vs =>
    let here := atVertex F base G c v
    match (probeWork F base G c v).value.1 with
    | some _ => here
    | none => here ++ visits F base G c vs

/-- Every backend is allowed its own charge on each trial. Summing those
charges over the recorded list gives exactly the production scan's work. -/
theorem scan_accounts (F : Backend n m) (base : ℕ) (G : Network n m)
    (c : Fin G.nE → ℕ) (vs : List (Fin G.nV)) :
    (scanWork F base G c vs).value.calls = (visits F base G c vs).length ∧
    (scanWork F base G c vs).ops =
      ((visits F base G c vs).map fun t => (priceOf F t).ops).sum := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨count,work⟩ := atVertex_accounts F base G c v
    cases h : (probeWork F base G c v).value.1 with
    | some hit => simpa only [scanWork, visits, h] using And.intro count work
    | none =>
      simp only [scanWork, visits, h, List.length_append, List.map_append, List.sum_append]
      exact ⟨congrArg₂ Nat.add count ih.1,congrArg₂ Nat.add work ih.2⟩

/-- Reading the recorded prices recovers the exact physical fork and
pairing selected by the original scan, or the conclusion that all failed. -/
theorem scan_passing (F : Backend n m) (base : ℕ) (G : Network n m)
    (c : Fin G.nE → ℕ) (vs : List (Fin G.nV)) :
    ((visits F base G c vs).find? fun t => decide ((priceOf F t).value = base)) =
      (scanWork F base G c vs).value.hit := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases h : (probeWork F base G c v).value.1 with
    | some hit =>
      simpa only [scanWork, visits, h] using (atVertex_passing F base G c v).trans h
    | none =>
      simp only [visits, scanWork, h, List.find?_append, atVertex_passing F base G c v,
        Option.none_or, ih]

/-- From either original capacity input, each visited recursive frame can
inspect a new pending list. Count the calls it makes, recover their actual
rounded price charges and bound their Newton reads on the original input. -/
def FromOriginal {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (W : ℕ) : Prop :=
  ∀ (root : RootCall),
    (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
    ∀ {frame : RootCall}, FrameHistory root frame →
    ∀ (J : Network frame.red frame.blue) (z : Fin J.nE → ℕ),
      ForkTagPotential.size J z ≤ 1 + frame.graph.nV + 11*frame.graph.nE →
      (∀ e, z e ≤ 1) → ∀ (base : ℕ) (vs : List (Fin J.nV)),
      let F := RoundedWarmBatchGrid.forkPrice
        (by have := frame.largeRed; omega : 0 < frame.red)
        (by have := frame.largeBlue; omega : 0 < frame.blue)
      let issued := visits F base J z vs
      let run := scanWork F base J z vs
      run.value.hit = (issued.find? fun t => decide ((priceOf F t).value = base)) ∧
      run.value.calls = issued.length ∧
      run.ops = (issued.map fun t => (priceOf F t).ops).sum ∧
      ∃ w ≤ W, ∀ t ∈ issued,
        let H := queryGraph t.split
        let d := queryCapacity t.split
        (∀ v : ℚ, NewtonRead H d v → v.num.natAbs.size ≤ w ∧ v.den.size ≤ w) ∧
        RecursiveScalarInput.SeedRegisters H w ∧ ∃ ha hb, ScalarReadRegisters.Registers (G:=H) ha hb d w

theorem of_stages {hn : 0<n} {hm : 0<m} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) : FromOriginal hn hm G c W := by
  intro root actual frame history J z room unit base vs
  let F := RoundedWarmBatchGrid.forkPrice
    (by have := frame.largeRed; omega : 0 < frame.red)
    (by have := frame.largeBlue; omega : 0 < frame.blue)
  obtain ⟨count,work⟩ := scan_accounts F base J z vs
  obtain ⟨w,small,get⟩ := stages.recursion
  refine ⟨(scan_passing F base J z vs).symm,count,work,w,small,?_⟩
  intro t _mem
  exact get root actual history (warm_fork_trial (x:=frame) (J:=J) (z:=z) room unit t.split)

theorem original_scans :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      FromOriginal hn hm G c (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,all⟩ := RoundedRunBounds.original
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  exact of_stages (all hn hm G c)

end Multiflow.DoubleClique.ForkPriceVisits
