import Multiflow.Complexity.Rounding.DoubleCliqueRepairDecodeExecution

/-! Original-input width of every emitted scalar in the signed-anchor,
protected rebase and kernel-correction executions, at the concrete sites
and queries of the chronological sign traversal. -/
namespace Multiflow.DoubleClique.ReaderExecution

open KernelSnap SignProtection
open SignedAnchorInput (basis)
open CompactTightSystem InputPolynomial
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open private PolynomialWidths.Bounded PolynomialWidths.const PolynomialWidths.add PolynomialWidths.mul
  PolynomialWidths.pow PolynomialWidths.mono from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths
open private SignedAnchorInput.polynomial from Multiflow.Complexity.Rounding.DoubleCliqueSignedAnchorInput
open private SignReader.protectedColumns from Multiflow.Complexity.Rounding.DoubleCliqueSignReader
open private SignExecutionSpine.tab SignExecutionSpine.anchor from Multiflow.Complexity.Rounding.DoubleCliqueSignExecutionSpine
open private RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
open private InputPolynomial.repair_shape from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {n m E d : ℕ} {G : Network n m}

private theorem width_poly {ι : Type} {s e c r l : ι→ℕ} (pos : ∀i,0<s i)
    (rows : PolynomialWidths.Bounded s e) (cols : PolynomialWidths.Bounded s c)
    (rank : PolynomialWidths.Bounded s r) (bits : PolynomialWidths.Bounded s l) :
    PolynomialWidths.Bounded s (fun i => SignedAnchorInput.width (e i) (c i) (r i) (l i)) := by
  obtain ⟨A,k,h⟩ := SignedAnchorInput.polynomial
  exact PolynomialWidths.mono (PolynomialWidths.mul (PolynomialWidths.const A)
    (PolynomialWidths.pow k (PolynomialWidths.add pos (PolynomialWidths.add pos
      (PolynomialWidths.add pos (PolynomialWidths.add pos (PolynomialWidths.const 1) rows) cols) rank) bits)))
    fun i => h _ _ _ _

private structure Shape where
  e : ℕ
  d : ℕ
  C : ZMatrix e d
  I : Finset (Fin d)
  L : ℕ

private def room (s : Shape) := 1+s.e+s.d+s.L

private theorem rank_le (C : ZMatrix E d) : (basis C).rank≤d := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (basis C).selected.injective

local macro "build_poly" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible apply PolynomialWidths.const
  | with_reducible apply PolynomialWidths.add (by assumption)
  | with_reducible apply PolynomialWidths.mul
  | with_reducible apply width_poly (by assumption))

theorem local_polynomial :
    ∃ A k : ℕ, ∀ {E d : ℕ} (C : ZMatrix E d) (I : Finset (Fin d)) (L : ℕ),
      max (snapWidth C L) (rebaseWidth C I L)≤A*(1+E+d+L)^k := by
  have pos (i : Shape) : 0<room i := by dsimp [room];omega
  have e : PolynomialWidths.Bounded room Shape.e := ⟨1,1,fun i => by simp [room];omega⟩
  have d : PolynomialWidths.Bounded room Shape.d := ⟨1,1,fun i => by simp [room];omega⟩
  have l : PolynomialWidths.Bounded room Shape.L := ⟨1,1,fun i => by simp [room]⟩
  have rank := PolynomialWidths.mono d (fun i => rank_le i.C)
  have first := PolynomialWidths.mono d (fun i => rank_le (SignReader.protectedColumns i.C i.I))
  have sn : PolynomialWidths.Bounded room (fun i => snapWidth i.C i.L) := by
    unfold snapWidth;build_poly
  have rb : PolynomialWidths.Bounded room (fun i => rebaseWidth i.C i.I i.L) := by
    unfold rebaseWidth readWidth;build_poly
  obtain ⟨A,k,h⟩ := PolynomialWidths.add pos sn rb
  exact ⟨A,k,fun C I L => (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (h ⟨_,_,C,I,L⟩)⟩

/-- The signed anchor, each reached narrow rebase, and the kernel snap on the
returned normalized point at each actual positive-error query. -/
def ReaderSites (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let r := SignExecutionSpine.run hn hm c
  let T := SignExecutionSpine.tab hn hm c
  let E := rowCount G
  let d := colCount G
  let K := StrongFeasibility.scale E d 1
  let Q := RepairSchedule.precision E d 2
  let rhs := coordinates (Vector.ofFn fun e => (OriginalRecoveryBits.rhsTable G c e:ℚ))
  let start := extractRun T.coeff rhs
  ((coordinates start.value=SignExecutionSpine.anchor hn hm c) ∧
    ∀ v∈start.writes,numdenWidth v≤W) ∧
  (∀ s∈r.trace.sites, 0<error s.active s.point →
    ¬4*(K:ℚ)*error s.active s.point<magnitude s.active s.point →
    let read := rebaseRun T.coeff s.active s.point
    read.value=rebaseTable (SignReader.build T.coeff s.active 2 (fun e i => (r.unit e i).trans (by norm_num))) s.point ∧
    ∀ v∈read.writes,numdenWidth v≤W) ∧
  ∀ q∈r.trace.queries (RepairExecutionWork.query K),
    ∃ (box : ∀ i, |q i|≤1) (can : ∃ v, (rational T.coeff).mulVec v=0 ∧ (∀ i,|v i|≤1) ∧ ∀ i,-v i≤q i),
      let trial := RepairWithAuxiliary.sparseTrial T.coeff T.cells r.same (RepairComparisonGrid.repairAuxiliary T.cells)
        q Q (RepairSchedule.precision_pos E d 2) box can
      let corrected := snapRun T.coeff (coordinates trial.point)
      corrected.value=(KernelSnap.solve T.coeff (coordinates trial.point)).point ∧
      ∀ v∈corrected.writes,numdenWidth v≤W

private theorem reader_sites :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) → ReaderSites hn hm t (A*(input G c)^k) := by
  obtain ⟨A,j,stages⟩ := RoundedRunBounds.original
  obtain ⟨D,l,trial⟩ := SignExecutionSpine.trial_polynomial
  obtain ⟨F,p,localWidth⟩ := local_polynomial
  let B := A+D+101
  let k := 2+j+l
  refine ⟨A+F*B^p,j+k*p,?_⟩
  intro n m hn hm G c t mode
  let N := input G c
  let W := A*N^j
  let V := D*(2+G.nV+G.nE)^l
  let P := F*B^p*N^(k*p)
  let T := SignExecutionSpine.tab hn hm t
  let r := SignExecutionSpine.run hn hm t
  let E := rowCount G
  let d := colCount G
  have pos : 0<N := by dsimp [N,input];omega
  have shape : 1+E+d≤101*N^2 := by
    simpa only [Nat.add_zero] using InputPolynomial.repair_shape G c 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have grow : 2+G.nV+G.nE≤N := by dsimp [N,input];omega
  have eb : 1+E+d≤101*N^k := shape.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by dsimp [k];omega)))
  have aw : W≤A*N^k := Nat.mul_le_mul_left A (Nat.pow_le_pow_right pos (by dsimp [k];omega))
  have bv : V≤D*N^k := Nat.mul_le_mul_left D ((Nat.pow_le_pow_left grow l).trans
    (Nat.pow_le_pow_right pos (by dsimp [k];omega)))
  have leaf (I : Finset (Fin d)) (L : ℕ) (size : L≤W ∨ L≤V) :
      max (snapWidth T.coeff L) (rebaseWidth T.coeff I L)≤P := by
    have arg : 1+E+d+L≤B*N^k := by
      dsimp only [B];rw [Nat.add_mul,Nat.add_mul]
      rcases size with a|b <;> omega
    exact (localWidth T.coeff I L).trans ((Nat.mul_le_mul_left F (Nat.pow_le_pow_left arg p)).trans_eq
      (by dsimp only [P];rw [mul_pow,←pow_mul,Nat.mul_assoc]))
  let Z := (A+F*B^p)*N^(j+k*p)
  have wZ : W≤Z := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right pos (Nat.le_add_right ..))
  have pZ : P≤Z := Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right pos (Nat.le_add_left ..))
  obtain ⟨U,uw,anchor⟩ := (stages hn hm G c).anchor
  obtain ⟨S,sw,sign⟩ := (stages hn hm G c).signs
  have fixed := (anchor t mode).1
  refine ⟨⟨congrArg coordinates (extract_value ..),?_⟩,?_,?_⟩
  · intro v hit
    rcases List.mem_append.mp hit with choose|read
    · exact (select_registers T.coeff r.unit _ fixed _ choose).trans (uw.trans wZ)
    · rw [select_value] at read
      exact (picked_registers T.coeff _ _ U fixed _ read).trans (uw.trans wZ)
  · intro s _ _ _
    have state := sign t mode r.same r.unit r.can _ _ _ s.reached
    refine ⟨rebase_value ..,fun q hit => ?_⟩
    exact (rebase_registers T.coeff r.unit s.active s.point S state.current _ hit).trans
      ((le_max_right ..).trans ((leaf s.active S (.inl sw)).trans pZ))
  · intro q hit
    obtain ⟨box,can,y,aff,err,_,writes⟩ := trial hn hm G t q hit
    refine ⟨box,can,snap_value ..,fun v mem => ?_⟩
    apply (snap_registers T.coeff r.unit _ V _ _ mem).trans ((le_max_left ..).trans ((leaf ∅ V (.inr le_rfl)).trans pZ))
    intro i
    have norm := writes i
    unfold coordinates
    rw [norm.2]
    exact norm.1.2.2.2.2.2

/-- The same input polynomial covers the reached reader calls, each mesh
to successor update, and the endpoint decode on each entered phase. -/
def AtInput (hn : 0<n) (hm : 0<m) (t : Fin G.nE→ℕ) (W : ℕ) :=
  (∃ U≤W, ReaderSites hn hm t U) ∧ (∃ U≤W, SignMeshExecution.AtInput hn hm t U) ∧
    (∃ U≤W, RepairDecodeExecution.AtInput hn hm t U)

theorem original :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) → AtInput hn hm t (A*(input G c)^k) := by
  obtain ⟨A,k,read⟩ := reader_sites
  obtain ⟨B,l,mesh⟩ := SignMeshExecution.original
  obtain ⟨D,j,decode⟩ := RepairDecodeExecution.original
  refine ⟨A+B+D,max (max k l) j,?_⟩
  intro n m hn hm G c t mode
  have pos : 0 < input G c := by unfold input;omega
  have cap {a e : ℕ} (cost : a≤A+B+D) (exp : e≤max (max k l) j) :=
    Nat.mul_le_mul cost (Nat.pow_le_pow_right pos exp)
  exact ⟨⟨_,cap (by omega) ((le_max_left k l).trans (le_max_left ..)),read hn hm G c t mode⟩,
    ⟨_,cap (by omega) ((le_max_right k l).trans (le_max_left ..)),mesh hn hm G c t mode⟩,
    ⟨_,cap (by omega) (le_max_right ..),decode hn hm G c t⟩⟩

end Multiflow.DoubleClique.ReaderExecution
