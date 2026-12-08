import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceLedger
import Multiflow.Complexity.Arithmetic.DoubleCliqueSharpArityWork

/-! The last original-capacity pricing round returns the indexed site vector
built by `SparseWitness.Prices.witness`. Construct the physical doubled edge
lengths from that winning label, recording the terminal-name comparisons. -/
namespace Multiflow.DoubleClique.RoundedDualOutput
open Multiflow.AlgorithmArithmeticSparse (Work)
open Island Island.EdgePriceQuery GeneratorChannels
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- The integer operands of a tested terminal-name equality. -/
inductive Test (n m : ℕ) where
  | left (a b : Fin n)
  | right (a b : Fin m)

def Test.operands : Test n m → ℕ × ℕ
  | .left a b => (a.val,b.val)
  | .right a b => (a.val,b.val)

private def same (q : Test n m) := decide (q.operands.1=q.operands.2)

private def one (q : Test n m) (yes no : ℕ) : ℕ × List (Test n m) :=
  (if same q then yes else no,[q])

/-- In the midpoint/midpoint case the blue names are compared only when the
red names agree. All remaining branches need at most one name comparison. -/
def read : Site n m → Site n m → ℕ × List (Test n m)
  | .center, .center => (0,[])
  | .center, .left _ | .center, .right _ | .left _, .center | .right _, .center => (2,[])
  | .center, .midpoint _ _ | .midpoint _ _, .center => (1,[])
  | .left a, .left b => one (.left a b) 0 4
  | .right a, .right b => one (.right a b) 0 4
  | .left _, .right _ | .right _, .left _ => (2,[])
  | .left a, .midpoint b _ => one (.left a b) 1 3
  | .midpoint b _, .left a => one (.left a b) 1 3
  | .right a, .midpoint _ b => one (.right a b) 1 3
  | .midpoint _ b, .right a => one (.right a b) 1 3
  | .midpoint a b, .midpoint i j =>
    if same (.left a i : Test n m) then
      let blue := one (.right b j : Test n m) 0 2
      (blue.1, .left a i :: blue.2)
    else (2,[.left a i])

theorem read_spec (p q : Site n m) :
    (read p q).1=siteDist p q ∧ (read p q).2.length≤2 := by
  cases p <;> cases q <;>
    simp [read,one,same,Test.operands,siteDist,leftPrice,rightPrice,Fin.ext_iff]
  split_ifs <;> simp_all

theorem test_operands (G : Network n m) (t : Test n m) :
    t.operands.1<G.nV ∧ t.operands.2<G.nV := by
  have arity : n+m≤G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  cases t with
  | left a b => simpa only [Test.operands] using
      (And.intro (by omega : a.val<G.nV) (by omega : b.val<G.nV))
  | right a b => simpa only [Test.operands] using
      (And.intro (by omega : a.val<G.nV) (by omega : b.val<G.nV))

private def atEdge (f : Pinned G) (e : Fin G.nE) :=
  let ends := G.edge e
  read (f.val ends.1) (f.val ends.2)

/-- The site closure of the pricing witness looks up its materialized site
vector. Evaluate each physical edge once, then project lengths and sum the
recorded bounds. Eight extra units per edge cover its indexed reads, writes,
and the bounded overhead of traversing the at-most-two-element test list. -/
def finish (f : {f : Pinned G // f∈minimizers G c}) :
    Work (Vector ℕ G.nE × {f : Pinned G // f∈minimizers G c}) :=
  let cells := Vector.ofFn (atEdge f.val)
  ⟨(cells.map Prod.fst,f), ∑ e : Fin G.nE, (8+cells[e].2.length)⟩

theorem finish_lengths (f : {f : Pinned G // f∈minimizers G c}) (e : Fin G.nE) :
    (finish f).value.1[e]=edgeLength f.val e := by
  simpa [finish,atEdge,edgeLength] using
    (read_spec (f.val.val (G.edge e).1) (f.val.val (G.edge e).2)).1

theorem finish_work (f : {f : Pinned G // f∈minimizers G c}) :
    (finish f).ops≤10*G.nE := by
  change (∑ e : Fin G.nE, (8+_)) ≤ _
  calc
    _ ≤ ∑ _e : Fin G.nE, 10 := by
      apply Finset.sum_le_sum
      intro e _
      have h := (read_spec (f.val.val (G.edge e).1) (f.val.val (G.edge e).2)).2
      simpa [atEdge] using Nat.add_le_add_left h 8
    _ = _ := by simp [Nat.mul_comm]

/-- Run the original price ledger once and retain the actual minimizing label
alongside the explicit twice-length table. -/
def solve (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    Work (Vector ℕ G.nE × {f : Pinned G // f∈minimizers G c}) :=
  let r := RoundedPriceLedger.solve hn hm c
  let output := finish r.label
  ⟨output.value,r.oracleOps+r.projectionOps+r.stepOps+output.ops⟩

theorem solve_label (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    (solve hn hm c).value.2=(RoundedPriceLedger.solve hn hm c).label := rfl

theorem solve_original (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    (solve hn hm c).value.2=(OptimizedPricing.RoundedGridReply.original hn hm c).1 := by
  exact congrArg Prod.fst (RoundedPriceLedger.view hn hm c)

theorem solve_lengths (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE) :
    (solve hn hm c).value.1[e]=edgeLength (solve hn hm c).value.2.val e :=
  finish_lengths _ e

/-- Physical endpoints are input vertex names. Compared terminal names and
the final doubled length are bounded independently of the capacities. -/
theorem output_registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE) :
    let out := (solve hn hm c).value
    let ends := G.edge e
    let cell := read (out.2.val.val ends.1) (out.2.val.val ends.2)
    ends.1.val<G.nV ∧ ends.2.val<G.nV ∧ cell.1=out.1[e] ∧ out.1[e]≤4 ∧
      cell.2.length≤2 ∧ ∀ t∈cell.2, t.operands.1<G.nV ∧ t.operands.2<G.nV := by
  dsimp only
  rw [solve_lengths]
  exact ⟨(G.edge e).1.isLt,(G.edge e).2.isLt,(read_spec ..).1,edgeLength_le_four ..,
    (read_spec ..).2,fun t _ => test_operands G t⟩

def coefficient := 2000000000000010

theorem solve_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    (solve hn hm c).ops ≤ coefficient * SharpArityWork.rate (inputSize G+1) := by
  let s := 1+G.nV+G.nE
  let N := inputSize G+1
  let L := 1+Nat.clog 2 N
  have sn : s≤N := by dsimp [s,N,inputSize]; omega
  have mono := Nat.pow_le_pow_left sn 4
  have lp : 0<L := by dsimp [L]; omega
  have logs : (1+Nat.clog 2 s)^6≤L^13 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 sn) 1) 6).trans
      (Nat.pow_le_pow_right lp (by decide))
  have mul : s^4*(1+Nat.clog 2 s)^6≤SharpArityWork.rate N :=
    Nat.mul_le_mul (mono.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) logs
  have np : 0<N := by dsimp [N]; omega
  have en : G.nE≤N := by dsimp [N,inputSize]; omega
  have quart : N≤N^4 := by simpa only [pow_one] using Nat.pow_le_pow_right np (by decide : 1≤4)
  have edge := (en.trans quart).trans (SharpArityWork.quartic N)
  have a := RoundedPriceLedger.work hn hm c
  have b := finish_work (RoundedPriceLedger.solve hn hm c).label
  change _ + _ ≤ coefficient*SharpArityWork.rate N
  unfold coefficient
  calc
    _ ≤ 2000000000000000*s^4*(1+Nat.clog 2 s)^6 + 10*G.nE := Nat.add_le_add a b
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      have := Nat.mul_le_mul_left 2000000000000000 mul
      omega


open Island RawPriceProgress CapacityRays RawPriceLoop OptimizedPricing
open private RawStepWork.round RawStepWork.Round RawStepWork.Round.action RawStepWork.Action
  RawStepWork.Action.done RawStepWork.Action.add RawStepWork.run from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private RawPriceLoop.space_lt RawPriceLoop.rank_le from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop
variable {H : ℕ}
private def terminalInput {c : Fin G.nE→ℕ} (z : RawStepWork.TerminalSupport c) (e : Fin G.nE) : ℕ :=
  (RawStepWork.stationary (z.rows.map Prod.fst)).1[e]

private theorem round_source (c : Fin G.nE→ℕ) (rs : List (Ray G)) (kept : Kept c rs)
    (dim : rs.length≤G.nE) (d : Direction G c rs) (oracle : RawStepWork.MeteredOracle G H)
    (g : Pinned G) (opt : g∈minimizers G c) (s : RawStepWork.TerminalSupport c)
    (h : RawStepWork.Round.action (RawStepWork.round c H rs kept dim d oracle)=.done g opt s) :
    ∃ legal, g=(oracle (terminalInput s) legal).1.label := by
  cases d with
  | zero old sel decomp =>
    subst rs
    simp only [RawStepWork.round] at h
    cases h
    exact ⟨_,rfl⟩
  | move old same u a pos eqn orth unit norm =>
    simp only [RawStepWork.round] at h
    split at h
    · generalize_proofs at h
      contradiction
    · contradiction

private theorem run_source (c : Fin G.nE→ℕ) (oracle : RawStepWork.MeteredOracle G H)
    (fuel : ℕ) (rs : List (Ray G)) (kept : Kept c rs)
    (dim : rs.length+fuel≤G.nE) (budget : G.nE≤Module.finrank ℚ (space rs)+fuel) :
    let r := RawStepWork.run c H oracle fuel rs kept dim budget
    ∃ legal, r.label.val=(oracle (terminalInput r.terminal) legal).1.label := by
  induction fuel generalizing rs with
  | zero =>
    rw [RawStepWork.run]
    split
    · rename_i g opt s eq
      exact round_source c rs kept _ _ oracle g opt s eq
    · rename_i ray fresh next eqn
      have inc := Submodule.finrank_lt_finrank_of_lt (RawPriceLoop.space_lt rs ray fresh)
      have cap := RawPriceLoop.rank_le (ray::rs)
      omega
  | succ j ih =>
    rw [RawStepWork.run]
    split
    · rename_i g opt s eq
      exact round_source c rs kept _ _ oracle g opt s eq
    · exact ih _ _ _ _

/-- The final label comes from the stationary bounded query of the physical
terminal support returned by this same original-capacity run. -/
theorem solve_witness (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    let r := RoundedPriceLedger.solve hn hm c
    let b := fun e : Fin G.nE => (RawStepWork.stationary (r.terminal.rows.map Prod.fst)).1[e]
    (solve hn hm c).value.2.val=(RoundedPriceCertificate.measuredSolve hn hm b).value.label := by
  have h := run_source c (RoundedPriceLedger.oracle hn hm) G.nE [] (by simp [Kept]) (by simp) (by omega)
  obtain ⟨legal,hit⟩ := h
  let r := RoundedPriceLedger.solve hn hm c
  let b := terminalInput r.terminal
  change r.label.val=(RoundedPriceCertificate.measuredSolve hn hm b).value.label
  change r.label.val=(RoundedGridReply.extraction hn hm b).answer.label at hit
  rw [hit,(RoundedGridReply.extraction hn hm b).label_eq,RoundedPriceCertificate.measuredSolve_value]

/-- The physical witness captures the materialized winning vector. Looking up
another endpoint reads a slot of this vector. -/
theorem witness_table (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    let tab := p.points hn hm
    let t := Threshold.search G (fun v : Fin G.nV => tab[v]) c
    let labels := Vector.ofFn fun v : Fin G.nV => tab[v].round t
    (p.witness hn hm c).val=fun v => labels[v] := rfl

end Multiflow.DoubleClique.RoundedDualOutput
