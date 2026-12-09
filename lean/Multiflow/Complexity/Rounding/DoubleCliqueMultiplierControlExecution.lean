import Multiflow.Complexity.Rounding.DoubleCliqueMultiplierScaleExecution
import Multiflow.Complexity.Pricing.DoubleCliqueScalarSetupExecution

/-! The two integer searches in the opening price certificate test squares
above the root and double their logarithm cursor past the target. The
source-level control registers include both kinds of unsuccessful test. -/
namespace Multiflow.DoubleClique.MultiplierControlExecution

open OptimizedPricing SparseNewton Barrier RecursiveRoundedPriceBits
open Multiflow.AlgorithmArithmeticSparse
open InputPolynomial (numdenWidth)
open private rootFrom logFrom logFrom_le logCost from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open private ScalarSetupExecution.size_of_nat ScalarSetupExecution.product_size from Multiflow.Complexity.Pricing.DoubleCliqueScalarSetupExecution

inductive Event where
  | rootZero
  | square (rowCount cursor : ℕ)
  | compare (target current : ℕ)
  | double (current : ℕ)
  | depth (old : ℕ)

def Event.registers : Event → List ℕ
  | .rootZero => [0]
  | .square r j => [r,j,j*j,j-1]
  | .compare t c => [t,c]
  | .double c => [c,c+c]
  | .depth d => [d,d+1]

def Event.work : Event → ℕ
  | .square _ _ => 3
  | _ => 1

private def root (r : ℕ) : ℕ → ℕ × List Event
  | 0 => (0,[.rootZero])
  | j+1 =>
    let e := Event.square r (j+1)
    if (j+1)*(j+1)≤r then (j+1,[e])
    else let next := root r j; (next.1,e::next.2)

private def logarithm (target current : ℕ) (pos : 0<current) : ℕ × List Event :=
  if h : current<target then
    let rest := logarithm target (current+current) (by omega)
    (rest.1+1,.compare target current :: .double current :: (rest.2++[.depth rest.1]))
  else (0,[.compare target current])
termination_by target-current

private theorem root_exact (r j : ℕ) :
    (root r j).1=(rootFrom r j).value ∧ ((root r j).2.map Event.work).sum=(rootFrom r j).ops := by
  induction j with
  | zero => simp [root,rootFrom,Event.work]
  | succ j ih =>
    by_cases h : (j+1)*(j+1)≤r <;> simp [root,rootFrom,h,ih,Event.work]

private theorem log_exact (t c : ℕ) (pos : 0<c) :
    (logarithm t c pos).1=(logFrom t c pos).value ∧
    ((logarithm t c pos).2.map Event.work).sum=(logFrom t c pos).ops := by
  rw [logarithm,logFrom]
  by_cases h : c<t
  · simp only [dif_pos h,List.map_cons,List.map_append,List.map_singleton,List.sum_cons,
      List.sum_append,List.sum_singleton,List.map_nil,List.sum_nil,Event.work]
    obtain ⟨val,cost⟩ := log_exact t (c+c) (by omega)
    constructor <;> omega
  · simp [h,Event.work]
termination_by t-c

variable {n m : ℕ} {G : Network n m}

def events (G : Network n m) (c : Fin G.nE → ℕ) : List Event :=
  let r := (rows G).length
  let t := 4*(r+1)*ratio c
  (root r r).2 ++ (logarithm t 1 (by decide)).2

theorem charge (c : Fin G.nE → ℕ) :
    ((events G c).map Event.work).sum+9=MultiplierScaleExecution.otherOps G c := by
  simp only [events,MultiplierScaleExecution.otherOps,List.map_append,List.sum_append,
    (root_exact ..).2,(log_exact ..).2,logCost]

private theorem root_bounds {W r j : ℕ} (h : j≤r) (rr : r.size≤W) (e : Event) (he : e∈(root r j).2) :
    ∀ z∈e.registers, z.size ≤ 2*W := by
  induction j with
  | zero =>
    obtain rfl := List.mem_singleton.mp he
    simp [Event.registers]
  | succ j ih =>
    have cur := (Nat.size_le_size h).trans rr
    have small := (Nat.size_le_size (Nat.le_succ j)).trans cur
    have sq := (ScalarSetupExecution.product_size (j+1) (j+1)).trans (Nat.add_le_add cur cur)
    have tested : ∀ z∈(Event.square r (j+1)).registers, z.size≤2*W := by
      simp only [Event.registers,List.mem_cons,List.not_mem_nil,or_false,Nat.add_sub_cancel]
      rintro z (rfl|rfl|rfl|rfl) <;> omega
    by_cases test : (j+1)*(j+1)≤r
    · simp only [root,if_pos test,List.mem_singleton] at he
      exact he ▸ tested
    · simp only [root,if_neg test,List.mem_cons] at he
      exact he.elim (fun eq => eq ▸ tested) (fun tail => ih (by omega) tail)

private theorem log_bounds (t c : ℕ) (pos : 0<c) (room : c≤2*t)
    (e : Event) (he : e∈(logarithm t c pos).2) : ∀ z∈e.registers, z≤2*t := by
  rw [logarithm] at he
  by_cases test : c<t
  · simp only [dif_pos test,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|tail|rfl
    · simp [Event.registers]; omega
    · simp [Event.registers]; omega
    · exact log_bounds t (c+c) (by omega) (by omega) e tail
    · have depth := (log_exact t (c+c) (by omega)).1
      have bound : (logFrom t (c+c) (by omega)).value ≤ t :=
        (logFrom_le t (c+c) (by omega) t).2 ((Nat.lt_two_pow_self.le).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
      simp [Event.registers]
      omega
  · simp only [dif_neg test,List.mem_singleton] at he
    subst e
    simp [Event.registers]
    omega
termination_by t-c

theorem bounded (c : Fin G.nE→ℕ) {W : ℕ} (regs : RecursiveScalarInput.ScheduleRegisters G c W) :
    ∀ e∈events G c, ∀ z∈e.registers, z.size≤2*W+2 := by
  let r := (rows G).length
  let B := ratio c
  let t := 4*(r+1)*B
  have rr : r.size≤W := ScalarSetupExecution.size_of_nat
    (regs.scalar _ (by simp [r,RecursiveScalarInput.scheduleScalars]))
  have hot : 4*((r:ℚ)+1)/(1/(B:ℚ))=(t:ℚ) := by simp [t,div_div_eq_mul_div]
  have target : t.size≤W := ScalarSetupExecution.size_of_nat (by
    rw [←hot]; exact regs.scalar _ (by simp [r,B,ratio,RecursiveScalarInput.scheduleScalars]))
  have bp : 0<B := by dsimp [B,ratio,BoundedQuery.ratio]; omega
  have tp : 0<t := by dsimp [t]; positivity
  intro e mem z hz
  rcases List.mem_append.mp mem with sq|log
  · exact (root_bounds (Nat.le_refl r) rr e sq z hz).trans (by omega)
  · have small := Nat.size_le_size (log_bounds t 1 (by decide) (by omega) e log z hz)
    have twice := ScalarSetupExecution.product_size 2 t
    have two : (2:ℕ).size=2 := by exact Nat.size_pow (n:=1)
    omega

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    ∀ e∈events G (ProjectionQueryBits.queryAt d a.rays), ∀ z∈e.registers, z.size≤2*W+2 := by
  obtain ⟨s,hs,schedule,_⟩ := stages.schedule
  exact fun e h z hz => (bounded _ (schedule d mode a ha) e h z hz).trans (by omega)

end Multiflow.DoubleClique.MultiplierControlExecution
