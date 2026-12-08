import Multiflow.Complexity.Rounding.DoubleCliqueSignSelectionReads

/-! Ordered sign scans from the physical protection loop. The returned
index is retained on ties and the empty active set starts at zero. -/
namespace Multiflow.DoubleClique.SignPeakExecution
open SignProtection InputPolynomial SignSelectionReads
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open private SignProtection.maximum SignProtection.Maximum.value SignProtection.Maximum.index
  SignProtection.Maximum.count SignProtection.activeList SignProtection.selectPeak
  from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
open private SignSelectionReads.zero SignSelectionReads.abs_fits from Multiflow.Complexity.Rounding.DoubleCliqueSignSelectionReads
open private SignInputStates.chosenBits from Multiflow.Complexity.Rounding.DoubleCliqueSignInputStates
open CompactTightSystem
variable {d n m : ℕ} {G : Network n m}

inductive Form where
  | negative | absolute

def Form.eval : Form → ℚ → ℚ
  | .negative, q => -q
  | .absolute, q => |q|

structure Test (d : ℕ) where
  index : Fin d
  coordinate : ℚ
  previous : ℚ
  candidate : ℚ
  stored : ℚ

def Test.Bounded (e : Test d) (W : ℕ) : Prop :=
  Fits W e.coordinate ∧ Fits W (-e.coordinate) ∧
    SignSelectionReads.Comparison e.previous e.candidate W ∧ Fits W e.stored

structure Result (d : ℕ) where
  value : ℚ
  index : Option (Fin d)
  tests : List (Test d)

def run (f : Form) (x : Vec d) : List (Fin d) → Result d
  | [] => ⟨0,none,[]⟩
  | i::rest =>
    let tail := run f x rest
    let y := f.eval (x i)
    let win := tail.value < y
    let v := if win then y else tail.value
    ⟨v,if win then some i else tail.index,tail.tests++[⟨i,x i,tail.value,y,v⟩]⟩

theorem result (f : Form) (x : Vec d) (xs : List (Fin d)) :
    let out := run f x xs
    let orig := SignProtection.maximum (fun i => f.eval (x i)) xs
    out.value=SignProtection.Maximum.value orig ∧ out.index=SignProtection.Maximum.index orig := by
  dsimp only
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    simp only [run, ih.1, ih.2]
    by_cases improve : SignProtection.Maximum.value (SignProtection.maximum (fun k => f.eval (x k)) xs)<f.eval (x i)
    all_goals simp [SignProtection.maximum,improve]

theorem comparisons (f : Form) (x : Vec d) (xs : List (Fin d)) :
    (run f x xs).tests.length=xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [run,ih]

private theorem raw_fits (f : Form) (x : ℚ) {W : ℕ} (h : Fits W (f.eval x)) : Fits W x := by
  cases f with
  | negative => simpa only [Form.eval,neg_neg] using h.opposite
  | absolute =>
    change Fits W |x| at h
    by_cases pos : 0≤x
    · rwa [abs_of_nonneg pos] at h
    · rw [abs_of_neg (lt_of_not_ge pos)] at h
      simpa only [neg_neg] using h.opposite

private theorem bounded (f : Form) (x : Vec d) (xs : List (Fin d)) {W : ℕ}
    (h : Scan (fun i => f.eval (x i)) W xs) : ∀ e∈(run f x xs).tests, e.Bounded W := by
  induction xs with
  | nil => simp only [run,List.not_mem_nil,false_implies,implies_true]
  | cons i xs ih =>
    intro e hit
    rcases List.mem_append.mp hit with earlier|here
    · exact ih h.2.2.2 e earlier
    · obtain rfl := List.mem_singleton.mp here
      have raw := raw_fits f (x i) h.1.right
      refine ⟨raw,raw.opposite,?_,?_⟩
      · simpa only [(result f x xs).1] using h.1
      · change Fits W (run f x (i::xs)).value
        rw [(result f x (i::xs)).1]
        exact h.2.1

structure AtPoint (I : Finset (Fin d)) (x : Vec d) (W : ℕ) : Prop where
  scans : ∀ f, let out := run f x (SignProtection.activeList I)
    out.value=peak I (fun i => f.eval (x i)) ∧
      out.tests.length=peakComparisons I (fun i => f.eval (x i)) ∧
      ∀ e∈out.tests, e.Bounded W
  pivot : ∀ pos : 0<magnitude I x,
    (run .absolute x (SignProtection.activeList I)).index=some (SignProtection.selectPeak I (fun i => |x i|) pos).val
  zeroGuard : SignSelectionReads.Comparison (error I x) 0 W

theorem atPoint {I : Finset (Fin d)} {x : Vec d} {W : ℕ} (h : Reads I x W) : AtPoint I x W := by
  refine ⟨?_,fun pos => (result .absolute x _).2.trans (h.winner pos).1,h.zeroTest⟩
  intro f
  refine ⟨(result f x _).1,(comparisons f x _).trans (SignProtection.Maximum.count _).symm,?_⟩
  apply bounded
  cases f
  · exact h.negative
  · exact h.absolute

def AtInput (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) :=
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let T := SparseCoefficients.compact hn f
  let b := fun i => (OriginalRecoveryBits.rhsTable G c i:ℚ)
  let x := coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value
  let E := rowCount G
  let d := colCount G
  let K := StrongFeasibility.scale E d 1
  ∀ same unit can t I y, SignInputStates.ProductionVisits T.coeff T.cells same unit x can t I y →
    let sm := fun e i => (unit e i).trans (by norm_num : (1:ℤ)≤2)
    let a := SignInputStates.chosenBits T.coeff I sm y K
    AtPoint I y W ∧ SignSelectionReads.Comparison (4*(K:ℚ)*error I y) (SignProtection.magnitude I y) W ∧ AtPoint I a W ∧
    ∀ ep : 0<error I a, ∃ available,
      let out := RepairWithAuxiliary.runWith T.coeff T.cells same (RepairComparisonGrid.repairAuxiliary T.cells)
        2 K (by decide) sm (RepairSchedule.scale_pos E d 2) (by dsimp [K,E,d,StrongFeasibility.scale];omega)
        (by dsimp [K,E,d,StrongFeasibility.scale];omega) I a ep available
      AtPoint I out.point W

private theorem of_selection {hn : 0<n} {hm : 0<m} {t : Fin G.nE→ℕ} {W : ℕ}
    (h : SignSelectionReads.Registers hn hm t W) : AtInput hn hm t W := by
  intro same unit can k I y reached
  obtain ⟨point,guard,selected,next⟩ := h same unit can k I y reached
  refine ⟨atPoint point,guard,atPoint selected,?_⟩
  intro pos
  obtain ⟨feasible,out⟩ := next pos
  exact ⟨feasible,atPoint out⟩

theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) → AtInput hn hm t (C*(input G c)^k) := by
  obtain ⟨C,k,both⟩ := SignSelectionReads.both
  exact ⟨C,k,fun hn hm _ c t mode => by
    rcases mode with rfl|rfl
    · exact of_selection (both hn hm _).1
    · exact of_selection (both hn hm c).2⟩

end Multiflow.DoubleClique.SignPeakExecution
