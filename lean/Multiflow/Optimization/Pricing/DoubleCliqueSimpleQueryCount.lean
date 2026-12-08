import Multiflow.Complexity.Recursion.AlgorithmTightAmortize
import Mathlib.Tactic.Ring

/-! Ordinary LP query counts for the simple, variable-terminal double-clique
algorithm. A query for a whole label is counted once, regardless of the
number of root-distance digits it returns. This is a count of value calls
for a scheduled reduction trace, not the arithmetic cost of an LP solver.
-/
namespace Multiflow.DoubleClique.SimpleQueryCount

open Multiflow.Algorithm.Recursion (visitBudget weighted_leaf weighted_one
  weighted_two weighted_bridge)

abbrev ForkTests := Bool × Bool × Bool

/-- Number of queries up to and including the first successful test. -/
def untilSuccess : List Bool → Nat
  | [] => 0
  | b :: bs => 1 + if b then 0 else untilSuccess bs

private theorem untilSuccess_le (xs : List Bool) : untilSuccess xs ≤ xs.length := by
  induction xs with
  | nil => simp [untilSuccess]
  | cons x xs ih => cases x <;> simp [untilSuccess]; omega

def forkOutcomes (p : ForkTests) : List Bool := [p.1, p.2.1, p.2.2]

private theorem forkBound (ps : List ForkTests) :
    untilSuccess (ps.flatMap forkOutcomes) ≤ 3 * ps.length := by
  apply (untilSuccess_le _).trans
  induction ps with
  | nil => simp
  | cons p ps ih => simp [forkOutcomes] at *; omega

/-- One encoded-label query per edge. Only a marked edge (some pair of
outcomes) can launch either of the two pure-share tests. -/
def edgeQueries : List (Option (Bool × Bool)) → Nat := fun es =>
  es.length + untilSuccess (es.flatMap fun
    | none => []
    | some (r,b) => [r,b])

private theorem edgeBound (es : List (Option (Bool × Bool))) :
    edgeQueries es ≤ 3 * es.length := by
  unfold edgeQueries
  have lengthBound : (es.flatMap fun
      | none => []
      | some (r,b) => [r,b]).length ≤ 2 * es.length := by
    induction es with
    | nil => simp
    | cons e es ih => cases e <;> simp_all <;> omega
  have h := untilSuccess_le (es.flatMap fun
    | none => []
    | some (r,b) => [r,b])
  omega

/-- A small-part block has a baseline and a final certificate call, and at
most three pairing tests for each normalized four-port gate. Within a block
the search restarts for each gate. -/
def blockQueries (bs : List (List ForkTests)) : Nat :=
  (bs.map fun gates => 2 + (gates.map fun p => untilSuccess (forkOutcomes p)).sum).sum

private theorem blockBound (bs : List (List ForkTests)) :
    blockQueries bs ≤ 3 * (bs.length + (bs.map List.length).sum) := by
  have each (gs : List ForkTests) :
      (gs.map fun p => untilSuccess (forkOutcomes p)).sum ≤ 3 * gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have h : untilSuccess (forkOutcomes g) ≤ 3 := untilSuccess_le _
      simp at *
      omega
  induction bs with
  | nil => simp [blockQueries]
  | cons g bs ih =>
    have h := each g
    simp [blockQueries] at *
    omega

/-- Local scan inputs. The window bounds the numbers of gates, ordinary
edges, original terminals, and the sum of blocks and local four-port gates.
These are the physical size comparisons supplied by the unit normalization. -/
structure Batch (window : Nat) where
  gates : List ForkTests
  edges : List (Option (Bool × Bool))
  terminals : Nat
  blocks : List (List ForkTests)
  gates_le : gates.length ≤ window
  edges_le : edges.length ≤ window
  terminals_le : terminals ≤ window
  blocks_le : blocks.length + (blocks.map List.length).sum ≤ window

/-- Reserve one pin query per terminal on each shore. Twelve fixed slots
cover the baseline queries, the open-shore checks and the at most three
additional witness queries on each shore. Unused slots may be dropped. -/
def Batch.queries {w} (b : Batch w) : Nat :=
  12 + untilSuccess (b.gates.flatMap forkOutcomes) + edgeQueries b.edges +
    2 * b.terminals + blockQueries b.blocks

theorem Batch.queries_le {w} (b : Batch w) : b.queries ≤ 12 * (w + 1) := by
  have a := forkBound b.gates
  have c := edgeBound b.edges
  have d := blockBound b.blocks
  have e := b.gates_le
  have f := b.edges_le
  have g := b.terminals_le
  have h := b.blocks_le
  unfold Batch.queries
  omega

/-- The index counts active ordinary vertices plus ordinary edges. A binary
component partition also represents a larger list by repeated partitions.
At a bridge the two small-shore calls can have different outcomes. A skipped
call is represented by 'skip' and costs nothing. -/
inductive Trace (window : Nat) : Nat → Type
  | skip {s} : Trace window s
  | leaf {s} (batch : Batch window) : Trace window s
  | reduce {s a} (batch : Batch window) (smaller : a < s) (child : Trace window a) :
      Trace window s
  | parts {s a b} (batch : Batch window) (apos : 0 < a) (bpos : 0 < b)
      (fit : a+b ≤ s) (left : Trace window a) (right : Trace window b) : Trace window s
  | bridge {s a b} (batch : Batch window) (small : a ≤ b) (lost : a+b < s)
      (first retry : Trace window a) (large : Trace window b) : Trace window s

def Trace.queries {w s} : Trace w s → Nat
  | .skip => 0
  | .leaf b => b.queries
  | .reduce b _ t => b.queries + t.queries
  | .parts b _ _ _ l r => b.queries + l.queries + r.queries
  | .bridge b _ _ l r t => b.queries + l.queries + t.queries + r.queries

private theorem traceBudget {w s} (t : Trace w s) :
    t.queries ≤ 12*(w+1)*visitBudget 0 s := by
  induction t with
  | skip => simp [Trace.queries]
  | @leaf s b =>
    have credit := weighted_leaf s
    simpa [Trace.queries] using b.queries_le.trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < visitBudget 0 s))
  | @reduce s a b h t ih =>
    have credit := weighted_one h
    have pay := Nat.mul_le_mul_left (12*(w+1)) credit
    simp only [Nat.mul_add] at pay
    simp only [Trace.queries]
    nlinarith [b.queries_le]
  | @parts s a d b pa pd h l r il ir =>
    have credit := weighted_two pa pd h
    have pay := Nat.mul_le_mul_left (12*(w+1)) credit
    simp only [Nat.mul_add] at pay
    simp only [Trace.queries]
    nlinarith [b.queries_le]
  | @bridge s a d b ha h l r t il ir it =>
    have credit := weighted_bridge ha h
    have pay := Nat.mul_le_mul_left (12*(w+1)) credit
    simp only [Nat.mul_add] at pay
    simp only [Trace.queries]
    nlinarith [b.queries_le]

/-- The simple recursion uses at most cubically many LP queries in one
unit instance, independently of the numerical values of its capacities. -/
theorem unit_queries {w s} (t : Trace w s) (root : s ≤ w) :
    t.queries ≤ 48 * (w + 1)^3 := by
  apply (traceBudget t).trans
  have sq := Nat.mul_le_mul root root
  simp only [visitBudget, Nat.zero_add, Nat.one_mul]
  calc
    12*(w+1)*(4*s*s+1) ≤ 12*(w+1)*(4*w*w+1) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ 48*(w+1)^3 := by nlinarith

structure Run where
  window : Nat
  root : Nat
  trace : Trace window root
  root_le : root ≤ window

/-- If normalization gives window+1 ≤ K*N³ per generator and there are
at most N generators, their unit-recursion LP calls total at most
48*K³*N¹⁰. The cost of producing generators and the cost per LP call
are separate. -/
theorem generator_queries (runs : List Run) (K N : Nat) (many : runs.length ≤ N)
    (normalized : ∀ r ∈ runs, r.window + 1 ≤ K*N^3) :
    (runs.map fun r => r.trace.queries).sum ≤ 48*K^3*N^10 := by
  have accum (rs : List Run) (good : ∀ r ∈ rs, r.window + 1 ≤ K*N^3) :
      (rs.map fun r => r.trace.queries).sum ≤ rs.length*(48*(K*N^3)^3) := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have first := (unit_queries r.trace r.root_le).trans
        (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (good r List.mem_cons_self) 3))
      have rest := ih (fun t ht => good t (.tail _ ht))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  calc
    _ ≤ runs.length*(48*(K*N^3)^3) := accum runs normalized
    _ ≤ N*(48*(K*N^3)^3) := Nat.mul_le_mul_right _ many
    _ = _ := by ring

private theorem sum_le_count_mul (xs : List Nat) {k : Nat}
    (bounded : ∀ x ∈ xs, x ≤ k) : xs.sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bounded x List.mem_cons_self
    have rest := ih (fun y hy => bounded y (.tail _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A tail route uses at most two ports of a vertex. Edgewise rounding to
the required parity adds at most two units for each incident physical edge.
Integer port visits overestimate the fractional tail contributions. -/
theorem residual_degree {d incident m : Nat} (visits : List Nat)
    (tails : visits.length ≤ m) (simple : ∀ k ∈ visits, k ≤ 2) (edges : incident ≤ m)
    (rounded : d ≤ visits.sum + 2*incident) : d ≤ 4*m := by
  have h := sum_le_count_mul visits simple
  omega

/-- Handshaking and the residual bound m+1 on each physical edge. -/
theorem residual_ports {m : Nat} (degrees caps : List Nat) (edges : caps.length ≤ m)
    (small : ∀ c ∈ caps, c ≤ m+1) (ends : degrees.sum ≤ 2*caps.sum) :
    degrees.sum ≤ 2*m*(m+1) := by
  have h := (sum_le_count_mul caps small).trans (Nat.mul_le_mul_right (m+1) edges)
  calc
    _ ≤ 2*caps.sum := ends
    _ ≤ 2*(m*(m+1)) := Nat.mul_le_mul_left 2 h
    _ = _ := by ring

private theorem squares_le {m : Nat} (degrees : List Nat)
    (bounded : ∀ d ∈ degrees, d ≤ 4*m) :
    (degrees.map fun d => d*d).sum ≤ (4*m)*degrees.sum := by
  induction degrees with
  | nil => simp
  | cons d ds ih =>
    have hd := Nat.mul_le_mul_right d (bounded d List.mem_cons_self)
    have rest := ih (fun t ht => bounded t (.tail _ ht))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- Two ports determine each crossing in the four-port replacement.
The window allowance counts physical input and gadget size. A common factor
C accommodates the extra constant-size local devices and the list of terminal
roots. No cubic-size hypothesis appears in this estimate. -/
theorem normalization_window {w n m C : Nat} (degrees : List Nat)
    (localDegree : ∀ d ∈ degrees, d ≤ 4*m) (ports : degrees.sum ≤ 2*m*(m+1))
    (gadget : w+1 ≤ C*(1 + 2*n + m*(m+1) + 2*(degrees.map fun d => d*d).sum)) :
    w+1 ≤ (20*C)*(2+n+m)^3 := by
  let N := 2+n+m
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hn : n ≤ N := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [N]; omega
  have hm' : m+1 ≤ N := by dsimp [N]; omega
  have hs := (squares_le degrees localDegree).trans (Nat.mul_le_mul_left (4*m) ports)
  have q : m*(m+1) ≤ N*N := Nat.mul_le_mul hm hm'
  have cube : m*m*(m+1) ≤ N*N*N := Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm'
  have h2 : N ≤ N*N := Nat.le_mul_of_pos_right N (by omega)
  have h3 : N*N ≤ N*N*N := Nat.le_mul_of_pos_right (N*N) (by omega)
  have physical : 1 + 2*n + m*(m+1) + 2*(degrees.map fun d => d*d).sum ≤ 20*N^3 := by
    nlinarith
  calc
    _ ≤ _ := gadget
    _ ≤ C*(20*N^3) := Nat.mul_le_mul_left C physical
    _ = _ := by change C*(20*N^3) = (20*C)*N^3; ring

/-- A physical size record for a normalized generator. The global exponent
is deduced from its local degree, total port count and crossing gadget. -/
structure SizedGenerator (n m C : Nat) extends Run where
  degrees : List Nat
  localDegree : ∀ d ∈ degrees, d ≤ 4*m
  ports : degrees.sum ≤ 2*m*(m+1)
  gadget : window+1 ≤ C*(1 + 2*n + m*(m+1) + 2*(degrees.map fun d => d*d).sum)

theorem normalized_generator_queries {n m C : Nat} (gs : List (SizedGenerator n m C))
    (many : gs.length ≤ m) :
    (gs.map fun g => g.trace.queries).sum ≤ 48*(20*C)^3*(2+n+m)^10 := by
  let rs := gs.map SizedGenerator.toRun
  have h := generator_queries rs (20*C) (2+n+m) (by simp [rs]; omega) (by
    intro r hr
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hr
    exact normalization_window g.degrees g.localDegree g.ports g.gadget)
  simpa [rs, List.map_map, Function.comp_def] using h

end Multiflow.DoubleClique.SimpleQueryCount
