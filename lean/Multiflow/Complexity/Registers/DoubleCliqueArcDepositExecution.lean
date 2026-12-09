import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOracleVisits
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds

/-! The arc table reads the row multipliers in order. An arc row multiplies
its mass by its physical orientation, then adds the signed mass to one cell.
Box rows make no rational write. A loop still performs both operations with
orientation zero. -/
namespace Multiflow.DoubleClique.ArcDepositExecution

open OptimizedPricing SparseNewton RowDual Barrier
open Multiflow.AlgorithmArithmeticCG (Fits)
open private RowDual.orientation RowDual.entry RowDual.deposit RowDual.deposit_get
  RowDual.accumulate RowDual.weightedNames RowDual.weightedNames_eq from Multiflow.Optimization.Rounding.DoubleCliqueRowArcs
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {n m : ℕ} {G : Network n m}

structure Event (G : Network n m) where
  coord : Coordinate n m
  edge : Fin G.nE
  sign : ℚ
  mass : ℚ
  before : ℚ

def Event.signed (v : Event G) := v.sign*v.mass
def Event.after (v : Event G) := v.before+v.signed
def Event.registers (v : Event G) := [v.sign,v.mass,v.before,v.signed,v.after]

def Event.put (tab : NetTable G) (v : Event G) : NetTable G :=
  let i := (number v.coord).val
  tab.set i (tab[i].set v.edge.val v.after)

private def trace (G : Network n m) : List (Kind G × ℚ) → NetTable G → List (Event G)
  | [],_ => []
  | a::tail,x =>
    let rest := trace G tail (RowDual.deposit G x a)
    match a.1 with
    | .arc i e u v => ⟨i,e,RowDual.orientation G e u v,a.2,x[(number i).val][e.val]⟩ :: rest
    | _ => rest

private def zeroTable (G : Network n m) : NetTable G := Vector.replicate (k n m) (Vector.replicate G.nE 0)

def events (G : Network n m) (w : RowIndex G → ℚ) := trace G (RowDual.weightedNames G w) (zeroTable G)
def writes (G : Network n m) (w : RowIndex G → ℚ) : List ℚ := (events G w).flatMap fun a => [a.signed,a.after]

private theorem replay (G : Network n m) (xs : List (Kind G × ℚ)) (tab : NetTable G) :
    (trace G xs tab).foldl Event.put tab = (RowDual.accumulate G xs tab).value := by
  induction xs generalizing tab with
  | nil => rfl
  | cons a tail ih =>
    rcases a with ⟨row,mass⟩
    cases row <;> exact ih _

/-- Replaying the writes in order produces exactly the table consumed by the
physical grid quantizer. -/
theorem table_eq (G : Network n m) (w : RowIndex G → ℚ) :
    (events G w).foldl Event.put (zeroTable G) = (netTable G w).value := replay G _ _

private def rowOverhead (G : Network n m) : List (Kind G × ℚ) → ℕ
  | [] => 0
  | a::tail => (match a.1 with | .arc .. => 10 | _ => 12) + rowOverhead G tail

private theorem trace_charge (G : Network n m) (xs : List (Kind G × ℚ)) (tab : NetTable G) :
    2*(trace G xs tab).length+rowOverhead G xs=12*xs.length := by
  induction xs generalizing tab with
  | nil => rfl
  | cons a tail ih =>
    have rest := ih (RowDual.deposit G tab a)
    rcases a with ⟨row,mass⟩
    cases row <;> simp only [trace,rowOverhead,List.length_cons] <;> omega

private theorem two_writes (es : List (Event G)) :
    (es.flatMap fun a => [a.signed,a.after]).length=2*es.length := by
  induction es with
  | nil => rfl
  | cons v tail ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega

/-- Setup loads all row weights and initializes the table. Row handling costs
12 on a box row and 10 beyond the two rational operations on an arc row. -/
def otherOps (G : Network n m) (w : RowIndex G → ℚ) :=
  8*(rows G).length+k n m*(1+G.nE)+8+rowOverhead G (RowDual.weightedNames G w)

theorem charge (G : Network n m) (w : RowIndex G → ℚ) :
    (netTable G w).ops=(writes G w).length+otherOps G w := by
  rw [netTable_ops]
  simp only [writes,two_writes,events,otherOps]
  have eqn := trace_charge G (RowDual.weightedNames G w) (zeroTable G)
  have len : (RowDual.weightedNames G w).length=(rows G).length := by
    rw [RowDual.weightedNames_eq,List.length_ofFn]
  omega

private def PrefixFits (G : Network n m) (xs : List (Kind G × ℚ)) (tab : NetTable G) (W : ℕ) : Prop :=
  ∀ pre post, xs=pre++post → ∀ (i : Coordinate n m) (e : Fin G.nE),
    Fits W (RowDual.accumulate G pre tab).value[(number i).val][e.val]

private theorem sign_fits {z : ℚ} {W : ℕ} (hz : Fits W z) (e : Fin G.nE) (u v : Fin G.nV) :
    Fits W (RowDual.orientation G e u v) ∧ Fits W (RowDual.orientation G e u v*z) := by
  have zero := (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le W)
  have one := (show Fits 0 1 by norm_num [Fits]).widen (Nat.zero_le W)
  unfold RowDual.orientation
  split
  · simpa using And.intro zero zero
  · split
    · simpa using And.intro one hz
    · simpa using And.intro one.opposite hz.opposite

private theorem trace_fits (G : Network n m) (xs : List (Kind G × ℚ)) (tab : NetTable G) {W : ℕ}
    (masses : ∀ a∈xs, Fits W a.2) (prefixes : PrefixFits G xs tab W) :
    ∀ a∈trace G xs tab, ∀ r∈a.registers, Fits W r := by
  induction xs generalizing tab with
  | nil => simp [trace]
  | cons a tail ih =>
    have later := ih (RowDual.deposit G tab a)
      (fun x hx => masses x (List.mem_cons_of_mem _ hx))
      (fun pre post eqn i e => prefixes (a::pre) post (congrArg (List.cons a) eqn) i e)
    have weight := masses a List.mem_cons_self
    rcases a with ⟨row,mass⟩
    cases row with
    | lower i => exact later
    | upper i => exact later
    | arc i e u v =>
      let event : Event G := ⟨i,e,RowDual.orientation G e u v,mass,tab[(number i).val][e.val]⟩
      have old : Fits W event.before := prefixes [] _ rfl i e
      have fresh := prefixes [(.arc i e u v,mass)] tail rfl i e
      change Fits W (RowDual.deposit G tab (.arc i e u v,mass))[(number i).val][e.val] at fresh
      rw [RowDual.deposit_get] at fresh
      have updated : Fits W event.after := by simpa [event, Event.after, Event.signed, RowDual.entry] using fresh
      obtain ⟨sgn,prod⟩ := sign_fits (G:=G) weight e u v
      intro item hi r hr
      rcases List.mem_cons.mp hi with first|rest
      · subst item
        simp only [Event.registers,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl
        exacts [sgn,weight,old,prod,updated]
      · exact later item rest r hr

/-- Every real multiplication and addition uses a bounded sign, row mass,
signed mass, old cell and new cell, including the final projected query. -/
theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a∈RoundedOracleVisits.measuredSites hn hm d) :
    let b := ProjectionQueryBits.queryAt d a.rays
    let w := RoundedGridReply.weights hn hm b
    ∀ event∈events G w, ∀ r∈event.registers, InputPolynomial.numdenWidth r≤W+1 := by
  dsimp only
  obtain ⟨w,small,all⟩ := stages.outer
  have seen : a∈ProjectionSearchBits.sites hn hm d := by rwa [RoundedOracleVisits.sites_eq] at ha
  have regs := (all d mode a seen).query
  let b := ProjectionQueryBits.queryAt d a.rays
  let masses := RoundedGridReply.weights hn hm b
  have bounded : ∀ event∈events G masses, ∀ r∈event.registers, Fits w r := by
    apply trace_fits
    · intro x mem
      rw [RowDual.weightedNames_eq] at mem
      obtain ⟨j,eq⟩ := List.mem_ofFn.mp mem
      subst x
      exact regs.mass j
    · intro pre post eqn i e
      have h := regs.arcPrefix pre.length i e
      change Fits w (RowDual.accumulate G ((RowDual.weightedNames G masses).take pre.length) (zeroTable G)).value[(number i).val][e.val] at h
      rw [eqn,List.take_left] at h
      exact h
  intro event mem r hr
  exact (fits_length (bounded event mem r hr)).trans (by omega)

theorem outer_write {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a∈ProjectionSearchBits.sites hn hm d) :
    let b := ProjectionQueryBits.queryAt d a.rays
    ∀ z∈writes G (RoundedGridReply.weights hn hm b), InputPolynomial.numdenWidth z≤W+1 := by
  dsimp only
  have seen : a∈RoundedOracleVisits.measuredSites hn hm d := by rwa [RoundedOracleVisits.sites_eq]
  intro z hz
  obtain ⟨ev,mem,hit⟩ := List.mem_flatMap.mp hz
  exact outer stages d mode a seen ev mem z (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl <;> simp [Event.registers])

end Multiflow.DoubleClique.ArcDepositExecution
