import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFloorBits

/-! Follow the four natural-number tests of the production floor estimate.
Only the cutoff path divides the affine sum by the modulus. A reciprocal
step forms the undivided constant, runs its child and adds the return value.
The short direct loop and the one-quotient exit work on natural numbers up
to the cast of their answer. -/
namespace Multiflow.DoubleClique.EuclideanEstimateExecution

open Multiflow.Algorithm.ArithmeticDivision FastFloor FastFloorBits
open private FastFloor.direct from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloorRun
open private smooth from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloorApprox
open private FastFloor.initial FastFloor.initial_spec FastFloor.startRun from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloorBlock

private def constant (A B Q : ℕ) : ℚ := (A:ℚ)*Q*(Q-1:ℕ)/2+(B:ℚ)*Q

/-- Three operations on the first term, one on the second, then the sum. -/
private def affineWrites (A B Q : ℕ) : List ℚ :=
  let u := (A:ℚ)*Q
  let v := u*(Q-1:ℕ)
  [u,v,v/2,(B:ℚ)*Q,constant A B Q]

private def affineRegisters (A B Q : ℕ) : List ℚ :=
  ([(A:ℚ),B,Q,(Q-1:ℕ),2] : List ℚ) ++ affineWrites A B Q

private theorem affine_mem {A B Q M : ℕ} {x : ℚ} (hx : x∈affineRegisters A B Q) : x∈affineTerms A B Q M := by
  simp only [affineRegisters,affineWrites,constant,affineTerms,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
  tauto

/-- Stored constructor arguments are exactly the quantities the selected
branch needs. `cost` retains the source allowance for the other operations. -/
inductive Evaluation where
  | direct (value : ℚ) (cost : ℕ)
  | empty
  | cutoff (A B Q M : ℕ)
  | one (quot cost : ℕ)
  | reciprocal (A B Q cost : ℕ) (child : Evaluation)

def Evaluation.value : Evaluation → ℚ
  | .direct z _ => z
  | .empty => 0
  | .cutoff A B Q M => constant A B Q/M
  | .one q _ => q
  | .reciprocal A B Q _ child => constant A B Q+child.value

def Evaluation.registers : Evaluation → List ℚ
  | .direct z _ => [z]
  | .empty => [0]
  | .cutoff A B Q M => affineTerms A B Q M
  | .one q _ => [(q:ℚ)]
  | .reciprocal A B Q _ child => affineRegisters A B Q ++ child.registers ++
      [child.value,constant A B Q+child.value]

def Evaluation.writes : Evaluation → List ℚ
  | .cutoff A B Q M => affineWrites A B Q ++ [constant A B Q/M]
  | .reciprocal A B Q _ child => affineWrites A B Q ++ child.writes ++ [constant A B Q+child.value]
  | _ => []

def Evaluation.otherOps : Evaluation → ℕ
  | .direct _ fee => fee+1
  | .empty => 2
  | .cutoff .. => 6
  | .one _ fee => fee+5
  | .reciprocal _ _ _ fee child => fee+child.otherOps

def Evaluation.depth : Evaluation → ℕ
  | .reciprocal _ _ _ _ child => child.depth+1
  | _ => 0

/-- The guard order matters: a short interval is evaluated directly even
if its carried quotient vanishes, and the cutoff precedes the one exit. -/
def replay (N E : ℕ) (s : State) : Evaluation :=
  if _small : s.n≤8 then .direct (FastFloor.direct s).value (FastFloor.direct s).work
  else if empty : s.q=0 then .empty
  else if _cut : s.q*E≤N then .cutoff s.M s.r s.q s.a
  else if _one : s.q=1 then
    let v := positive s.r s.a (s.apos (by omega))
    .one v.quot v.work
  else
    let live : 0<s.q := by omega
    let mv := s.advance live
    let v := positive s.M s.a (s.apos live)
    let w := positive s.r s.a (s.apos live)
    .reciprocal v.quot w.quot s.q mv.ops (replay N E mv.child)
termination_by s.M
decreasing_by exact (s.advance _).short.1.trans_lt s.slope

/-- The replay returns the production estimate, follows a recursion of
exactly its reported depth, and splits the original work allowance. -/
theorem agreement (N E : ℕ) (s : State) (hs : s.n≤N) :
    let a := replay N E s
    let z := run N E s hs
    a.value=z.value ∧ a.depth=z.depth ∧ z.work=a.writes.length+a.otherOps := by
  induction s, hs using (run.induct N E) with
  | case1 s hs small =>
    dsimp only
    rw [replay,run]
    simp only [dif_pos small]
    exact ⟨rfl,rfl,by simp [Evaluation.writes,Evaluation.otherOps]⟩
  | case2 s hs big empty _ =>
    dsimp only
    rw [replay,run]
    simp only [dif_neg big,dif_pos empty]
    exact ⟨rfl,rfl,rfl⟩
  | case3 s hs big ne cut =>
    dsimp only
    rw [replay,run]
    simp only [dif_neg big,dif_neg ne,dif_pos cut]
    exact ⟨rfl,rfl,rfl⟩
  | case4 s hs big ne far one k _ _ _ _ =>
    dsimp only
    rw [replay,run]
    simp only [dif_neg big,dif_neg ne,dif_neg far,dif_pos one]
    exact ⟨rfl,rfl,by simp [Evaluation.writes,Evaluation.otherOps]⟩
  | case5 s hs big ne far one live mv nn _ _ ih _ =>
    obtain ⟨val,depth,cost⟩ := ih
    dsimp only
    rw [replay,run]
    simp only [dif_neg big,dif_neg ne,dif_neg far,dif_neg one]
    refine ⟨congrArg ((mv.constant)+·) val,congrArg (·+1) depth,?_⟩
    simp only [Evaluation.writes,Evaluation.otherOps,List.length_append,affineWrites,List.length_cons,List.length_nil]
    omega

/-- This depth bound is the one certified by the production `Report.trace`. -/
theorem depth_bound (N E : ℕ) (s : State) (hs : s.n≤N) :
    (replay N E s).depth≤2*Nat.clog 2 (3*E) :=
  (agreement N E s hs).2.1.trans_le ((run N E s hs).trace.length_bound hs)

private def Observed (N E : ℕ) (origin : State) (x : ℚ) : Prop :=
  ∃ t, StateVisit origin t ∧ ((∃ ht : t.n≤N, x=(run N E t ht).value) ∨
    x∈affineTerms t.M t.r t.q t.a ∨ ∃live : 0<t.q,
      x∈affineTerms (positive t.M t.a (t.apos live)).quot (positive t.r t.a (t.apos live)).quot t.q t.a)

private theorem result_seen (N E : ℕ) (s : State) (hs : s.n≤N) {origin : State} (reached : StateVisit origin s) :
    Observed N E origin (replay N E s).value := ⟨s,reached,.inl ⟨hs,(agreement N E s hs).1⟩⟩

private theorem registers_seen (N E : ℕ) (s : State) (hs : s.n≤N) :
    ∀ {origin : State}, StateVisit origin s → ∀ x∈(replay N E s).registers, Observed N E origin x := by
  induction s,hs using (run.induct N E) with
  | case1 s hs small =>
    intro origin reached x mem
    have val := result_seen N E s hs reached
    rw [replay,dif_pos small] at val mem
    exact (List.mem_singleton.mp mem) ▸ val
  | case2 s hs big empty _ =>
    intro origin reached x mem
    have val := result_seen N E s hs reached
    rw [replay,dif_neg big,dif_pos empty] at val mem
    exact (List.mem_singleton.mp mem) ▸ val
  | case3 s hs big ne cut =>
    intro origin reached x mem
    rw [replay,dif_neg big,dif_neg ne,dif_pos cut] at mem
    exact ⟨s,reached,.inr (.inl mem)⟩
  | case4 s hs big ne far one k _ _ _ =>
    intro origin reached x mem
    have val := result_seen N E s hs reached
    rw [replay,dif_neg big,dif_neg ne,dif_neg far,dif_pos one] at val mem
    exact (List.mem_singleton.mp mem) ▸ val
  | case5 s hs big ne far one live mv nn _ _ ih =>
    intro origin reached x mem
    have parent := result_seen N E s hs reached
    rw [replay,dif_neg big,dif_neg ne,dif_neg far,dif_neg one] at parent mem
    rcases List.mem_append.mp mem with first|last
    · rcases List.mem_append.mp first with affine|child
      · exact ⟨s,reached,.inr (.inr ⟨live,affine_mem affine⟩)⟩
      · exact ih (.child reached live) x child
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl|rfl
      · exact result_seen N E mv.child nn (.child reached live)
      · exact parent

def registers (N E : ℕ) (s : State) (_hs : s.n≤N) := (replay N E s).registers

theorem classify (N E : ℕ) (s : State) (hs : s.n≤N) (x : ℚ) (mem : x∈registers N E s hs) :
    ∃ t, StateVisit s t ∧ ((∃ ht : t.n≤N, x=(run N E t ht).value) ∨
      x∈affineTerms t.M t.r t.q t.a ∨ ∃live : 0<t.q,
      x∈affineTerms (positive t.M t.a (t.apos live)).quot (positive t.r t.a (t.apos live)).quot t.q t.a) :=
  registers_seen N E s hs .initial x mem

private theorem write_mem (a : Evaluation) : ∀ x∈a.writes, x∈a.registers := by
  induction a with
  | direct z fee => simp [Evaluation.writes]
  | empty => simp [Evaluation.writes]
  | one q fee => simp [Evaluation.writes]
  | cutoff A B Q M =>
    intro x hx
    rcases List.mem_append.mp hx with w|q
    · exact affine_mem (List.mem_append_right _ w)
    · obtain rfl := List.mem_singleton.mp q
      simp [Evaluation.registers,affineTerms,constant]
  | reciprocal A B Q cost child ih =>
    intro x hx
    rcases List.mem_append.mp hx with head|sum
    · rcases List.mem_append.mp head with affine|nested
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ affine))
      · exact List.mem_append_left _ (List.mem_append_right _ (ih x nested))
    · obtain rfl := List.mem_singleton.mp sum
      simp [Evaluation.registers]

section Block
variable (q a n b Q R : ℕ) (slope : a<q) (start : b<q) (rem : R<q) (prod : a*n=q*Q+R) (E : ℕ)
include prod

private abbrev source := FastFloor.initial q a n b Q R slope start rem prod

/-- Register and arithmetic-write lists for a block's actual shifted start. -/
def startRegisters := (replay n E (source q a n b Q R slope start rem prod)).registers
def startWrites := (replay n E (source q a n b Q R slope start rem prod)).writes
def startOtherOps := (replay n E (source q a n b Q R slope start rem prod)).otherOps+4

theorem start_charge : (FastFloor.startRun q a n b Q R slope start rem prod E).work =
    (startWrites q a n b Q R slope start rem prod E).length + startOtherOps q a n b Q R slope start rem prod E := by
  let s := source q a n b Q R slope start rem prod
  have hs : s.n≤n := (FastFloor.initial_spec q a n b Q R slope start rem prod).1.le
  change (run n E s hs).work+4 = (replay n E s).writes.length+((replay n E s).otherOps+4)
  rw [(agreement n E s hs).2.2,Nat.add_assoc]

theorem start_write_mem (x : ℚ) (hx : x∈startWrites q a n b Q R slope start rem prod E) :
    x∈startRegisters q a n b Q R slope start rem prod E := write_mem _ x hx

theorem start_classify (x : ℚ) (mem : x∈startRegisters q a n b Q R slope start rem prod E) :
    ∃ t, StateVisit (FastFloor.initial q a n b Q R slope start rem prod) t ∧
      ((∃ ht : t.n≤n, x=(run n E t ht).value) ∨ x∈affineTerms t.M t.r t.q t.a ∨ ∃live : 0<t.q,
      x∈affineTerms (positive t.M t.a (t.apos live)).quot (positive t.r t.a (t.apos live)).quot t.q t.a) :=
  classify n E _ (FastFloor.initial_spec q a n b Q R slope start rem prod).1.le x mem

end Block
end Multiflow.DoubleClique.EuclideanEstimateExecution
