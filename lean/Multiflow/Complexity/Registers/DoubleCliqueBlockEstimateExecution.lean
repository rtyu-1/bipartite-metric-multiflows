import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueEuclideanEstimateExecution

/-! One dyadic block is scored by summing a row for each slope. Each row
calls the Euclidean estimator at two offsets. Its observations retain both
internal traces, while its charge includes each Euclidean field write, the
subtraction, optional carry and final row addition. The two Euclidean
integer allowances and the offset bookkeeping account for the rest. -/
namespace Multiflow.DoubleClique.BlockEstimateExecution

open Multiflow.Algorithm.ArithmeticDivision FastFloor DyadicCache
open Multiflow.AlgorithmArithmeticCG (Work)
open FastFloorBits
open private FastFloor.startRun FastFloor.initial FastFloor.initial_spec from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloorBlock
open private FastMultiplier.total FastMultiplier.estimate from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastMultiplier
open private FastFloorBits.row from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFloorBits

structure Trace where
  value : ℚ
  writes : List ℚ
  otherOps : ℕ
  observations : List ℚ

variable {p q : ℕ} {a : Fin p → ℕ}

private def startValue (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (prod : a*n=q*Q+R) (E : ℕ) : ℚ :=
  (EuclideanEstimateExecution.replay n E (FastFloor.initial q a n b Q R slope start rem prod)).value

private theorem start_value (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (prod : a*n=q*Q+R) (E : ℕ) :
    startValue q a n b Q R slope start rem prod E = (FastFloor.startRun q a n b Q R slope start rem prod E).value :=
  (EuclideanEstimateExecution.agreement n E _ (FastFloor.initial_spec q a n b Q R slope start rem prod).1.le).1

/-- Only the taken offset branch contributes a high Euclidean call. Both
startRun reports include their four integer initialization operations. -/
private def rowTrace (small : ∀i,a i<q) (h E : ℕ) (th : h≤q)
    (b : Block a q) {lo : ℕ} (o : Origin a q lo) (i : Fin p) : Trace :=
  let P := b.products.data[i]
  let run (t : ℕ) (ht : t<q) :=
    startValue q (a i) b.len t P.1 P.2 (small i) ht (b.products.small i) (b.products.equation i) E
  let regs (t : ℕ) (ht : t<q) :=
    EuclideanEstimateExecution.startRegisters q (a i) b.len t P.1 P.2 (small i) ht
      (b.products.small i) (b.products.equation i) E
  let paid (t : ℕ) (ht : t<q) :=
    EuclideanEstimateExecution.startWrites q (a i) b.len t P.1 P.2 (small i) ht
      (b.products.small i) (b.products.equation i) E
  let other (t : ℕ) (ht : t<q) :=
    EuclideanEstimateExecution.startOtherOps q (a i) b.len t P.1 P.2 (small i) ht
      (b.products.small i) (b.products.equation i) E
  let low := run o.data[i] (o.small i)
  let first := regs o.data[i] (o.small i)
  let shifted := o.data[i]+(q-h)
  let terms := blockTerms q (a i) b.len o.data[i] P.1 P.2 h E (small i)
    (o.small i) (b.products.small i) (b.products.equation i)
  if short : shifted<q then
    let high := run shifted short
    let out := high-low
    ⟨out,paid o.data[i] (o.small i) ++ paid shifted short ++ [out],
      other o.data[i] (o.small i)+other shifted short+3,first ++ regs shifted short ++ terms⟩
  else
    have reduced : shifted-q<q := by
      have start := o.small i
      dsimp only [shifted] at *
      omega
    let high := run (shifted-q) reduced
    let carry := (b.len:ℚ)+high
    let out := carry-low
    ⟨out,paid o.data[i] (o.small i) ++ paid (shifted-q) reduced ++ [carry,out],
      other o.data[i] (o.small i)+other (shifted-q) reduced+4,
      first ++ regs (shifted-q) reduced ++ terms⟩

private theorem row_value (small : ∀i,a i<q) (h E : ℕ) (th : h≤q)
    (b : Block a q) {lo : ℕ} (o : Origin a q lo) (i : Fin p) :
    (rowTrace small h E th b o i).value = (FastFloorBits.row small h E th b o i).value := by
  dsimp only [rowTrace,FastFloorBits.row,blockBad]
  split <;> simp_all only [dif_pos,dif_neg,start_value]

private theorem row_charge (small : ∀i,a i<q) (h E : ℕ) (th : h≤q)
    (b : Block a q) {lo : ℕ} (o : Origin a q lo) (i : Fin p) :
    let r := rowTrace small h E th b o i
    r.writes.length+r.otherOps = (FastFloorBits.row small h E th b o i).ops := by
  dsimp only [rowTrace,FastFloorBits.row,blockBad]
  split <;> simp_all only [dif_pos,dif_neg,List.length_append,List.length_cons,List.length_nil,
    EuclideanEstimateExecution.start_charge] <;> omega

private theorem row_observed (small : ∀i,a i<q) (h E : ℕ) (th : h≤q)
    (b : Block a q) {lo : ℕ} (o : Origin a q lo) (i : Fin p) (x : ℚ) :
    x ∈ (rowTrace small h E th b o i).observations → AtBlock small h E th b o x := by
  let P := b.products.data[i]
  have inside (off : ℕ) (short : off<q)
      (mem : x∈EuclideanEstimateExecution.startRegisters q (a i) b.len off P.1 P.2
        (small i) short (b.products.small i) (b.products.equation i) E) : AtBlock small h E th b o x := by
    obtain ⟨s,seen,what⟩ := EuclideanEstimateExecution.start_classify q (a i) b.len off P.1 P.2
      (small i) short (b.products.small i) (b.products.equation i) E x mem
    exact .euclidean i off short s seen what
  dsimp only [rowTrace]
  split <;> intro mem <;> rcases List.mem_append.mp mem with starts | terms
  · rcases List.mem_append.mp starts with low | high
    · exact inside _ _ low
    · exact inside _ _ high
  · exact .difference i terms
  · rcases List.mem_append.mp starts with low | high
    · exact inside _ _ low
    · exact inside _ _ high
  · exact .difference i terms

private theorem row_write (small : ∀i,a i<q) (h E : ℕ) (th : h≤q)
    (b : Block a q) {lo : ℕ} (o : Origin a q lo) (i : Fin p) (x : ℚ)
    (mem : x∈(rowTrace small h E th b o i).writes) : AtBlock small h E th b o x := by
  let P := b.products.data[i]
  have atStart (off : ℕ) (short : off<q) (m : x∈EuclideanEstimateExecution.startWrites
      q (a i) b.len off P.1 P.2 (small i) short (b.products.small i) (b.products.equation i) E) :
      AtBlock small h E th b o x := by
    have seen := EuclideanEstimateExecution.start_write_mem q (a i) b.len off P.1 P.2
      (small i) short (b.products.small i) (b.products.equation i) E x m
    obtain ⟨s,v,reg⟩ := EuclideanEstimateExecution.start_classify q (a i) b.len off P.1 P.2
      (small i) short (b.products.small i) (b.products.equation i) E x seen
    exact .euclidean i off short s v reg
  by_cases short : o.data[i]+(q-h)<q
  · simp only [rowTrace,dif_pos short,List.mem_append,List.mem_singleton] at mem
    rcases mem with (low|high)|rfl
    · exact atStart _ _ low
    · exact atStart _ _ high
    · apply AtBlock.difference i
      simp only [blockTerms,dif_pos short,start_value,List.mem_cons,List.not_mem_nil,or_false,or_true,true_or]
  · simp only [rowTrace,dif_neg short,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (low|high)|(rfl|rfl)
    · exact atStart _ _ low
    · exact atStart _ _ high
    · apply AtBlock.difference i
      simp only [blockTerms,dif_neg short,start_value,List.mem_cons,List.not_mem_nil,or_false,or_true,true_or]
    · apply AtBlock.difference i
      simp only [blockTerms,dif_neg short,start_value,List.mem_cons,List.not_mem_nil,or_false,or_true,true_or]

/-- A row obtains its own estimate before the rest; the addition is made
when the suffix returns. Each written subtotal is attached to that suffix. -/
private def sumRows (f : Fin p → Trace) : List (Fin p) → Trace
  | [] => ⟨0,[],0,[0]⟩
  | i::is =>
    let r := f i
    let tail := sumRows f is
    let s := r.value+tail.value
    ⟨s,r.writes ++ tail.writes ++ [s],r.otherOps+tail.otherOps,
      r.observations ++ tail.observations ++ [s]⟩

private theorem sum_value (f : Fin p → Trace) (g : Fin p → Work ℚ) (agree : ∀ i,(f i).value=(g i).value)
    (is : List (Fin p)) : (sumRows f is).value=(FastMultiplier.total g is).value := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sumRows,FastMultiplier.total,ih,agree]

private theorem sum_charge (f : Fin p → Trace) (g : Fin p → Work ℚ)
    (agree : ∀i,(f i).writes.length+(f i).otherOps=(g i).ops) (is : List (Fin p)) :
    (sumRows f is).writes.length+(sumRows f is).otherOps=(FastMultiplier.total g is).ops := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have entry := agree i
    simp only [sumRows,FastMultiplier.total,List.length_append,List.length_cons,List.length_nil]
    omega

def replay (small : ∀i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ)
    (o : Origin a q lo) : Trace := sumRows (rowTrace small h E th b o) (List.finRange p)

theorem replay_value (small : ∀i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ)
    (o : Origin a q lo) : (replay small h E th b lo o).value=(FastMultiplier.estimate small h E th b lo o).value :=
  sum_value _ _ (row_value small h E th b o) _

theorem replay_charge (small : ∀i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ)
    (o : Origin a q lo) :
    let r := replay small h E th b lo o
    r.writes.length+r.otherOps=(FastMultiplier.estimate small h E th b lo o).ops :=
  sum_charge _ _ (row_charge small h E th b o) _

private theorem sum_observed (small : ∀i,a i<q) (h E : ℕ) (th : h≤q)
    (b : Block a q) {lo : ℕ} (o : Origin a q lo) (is : List (Fin p)) (sub : is.Sublist (List.finRange p)) :
    let z := sumRows (rowTrace small h E th b o) is
    ∀ x, (x∈z.observations ∨ x∈z.writes) → AtBlock small h E th b o x := by
  dsimp only
  induction is with
  | nil =>
    intro x mem
    have zero : x=0 := by simpa [sumRows] using mem
    subst x
    exact AtBlock.subtotal [] sub
  | cons i is ih =>
    let f := rowTrace small h E th b o
    have tail := ih ((List.Sublist.cons i (List.Sublist.refl is)).trans sub)
    have endRow : AtBlock small h E th b o (sumRows f (i::is)).value := by
      rw [sum_value f _ (row_value small h E th b o)]
      exact .subtotal _ sub
    intro x mem
    rcases mem with observed | written
    · rcases List.mem_append.mp observed with earlier | last
      · rcases List.mem_append.mp earlier with head | rest
        · exact row_observed small h E th b o i x head
        · exact tail x (.inl rest)
      · obtain rfl := List.mem_singleton.mp last
        exact endRow
    · rcases List.mem_append.mp written with earlier | last
      · rcases List.mem_append.mp earlier with head | rest
        · exact row_write small h E th b o i x head
        · exact tail x (.inr rest)
      · obtain rfl := List.mem_singleton.mp last
        exact endRow

/-- Includes the returned estimate of the empty index list as well. -/
def registers (small : ∀i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ)
    (o : Origin a q lo) : List ℚ :=
  let z := replay small h E th b lo o
  z.observations ++ [z.value]

theorem observed (small : ∀i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ)
    (o : Origin a q lo) (x : ℚ) (mem : x ∈ (replay small h E th b lo o).observations) :
    AtBlock small h E th b o x :=
  sum_observed small h E th b o _ (List.Sublist.refl _) x (.inl mem)

theorem writes_observed (small : ∀i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ)
    (o : Origin a q lo) (x : ℚ) (mem : x ∈ (replay small h E th b lo o).writes) :
    AtBlock small h E th b o x :=
  sum_observed small h E th b o _ (List.Sublist.refl _) x (.inr mem)

theorem of_mem (small : ∀i,a i<q) (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ)
    (o : Origin a q lo) (x : ℚ) (mem : x ∈ registers small h E th b lo o) :
    AtBlock small h E th b o x := by
  rcases List.mem_append.mp mem with visit | last
  · exact observed small h E th b lo o x visit
  · obtain rfl := List.mem_singleton.mp last
    rw [replay_value]
    exact .comparison

end Multiflow.DoubleClique.BlockEstimateExecution
