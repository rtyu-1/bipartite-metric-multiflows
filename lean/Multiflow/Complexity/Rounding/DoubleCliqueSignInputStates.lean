import Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

/-! The outer sign loop starts at the signed preimage of the submitted
capacities. At each reached state it chooses an anchor before rounding a
normalized coordinate to form a query. -/
namespace Multiflow.DoubleClique.SignInputStates
open CompactTightSystem OriginalRecoveryBits SignProtection ProtectedReaderBits
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open Multiflow.AlgorithmArithmetic.InitialCentral (SparseNewton.matrix)
open private Multiflow.DoubleClique.RepairMesh.clip from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
variable {n m : ℕ} {G : Network n m}

private def chosenBits {E d : ℕ} (T : KernelSnap.ZMatrix E d) (I : Finset (Fin d))
    (sm : ∀ e j, |T e j|≤2) (x : Vec d) (K : ℕ) :=
  RepairExecutionWork.selected (SignReader.build T I 2 sm) K x

/-- Record the current state, the comparison selecting the next anchor, and
the operations on each coordinate of the selected anchor up to the mesh row. -/
structure Stage {E d : ℕ} (T : KernelSnap.ZMatrix E d) (sm : ∀ e j, |T e j|≤2)
    (I : Finset (Fin d)) (x : Vec d) (K Q W : ℕ) : Prop where
  current : ∀ i, Fits W (x i)
  error : Fits W (SignProtection.error I x)
  magnitude : Fits W (SignProtection.magnitude I x)
  comparison : Fits W (4*(K:ℚ)*SignProtection.error I x)
  query : ∀ i : Fin d,
    let a := chosenBits T I sm x K
    let s := (K:ℚ)*SignProtection.error I a
    let raw := a i/s
    let clipped := Multiflow.DoubleClique.RepairMesh.clip raw
    let v := (Q:ℚ)*(1-clipped)
    Fits W (a i) ∧ Fits W s ∧ Fits W raw ∧ Fits W clipped ∧ Fits W v ∧
    ∀ z∈(RawProjectionBits.descentTrace (Nat.clog 2 (2*Q+1)) v).2, Fits W z

private theorem chosen_stored {E d : ℕ} (T : KernelSnap.ZMatrix E d) (unit : ∀ e i, |T e i|≤1)
    (I : Finset (Fin d)) (sm : ∀ e i, |T e i|≤2) (K : ℕ) {B A : ℕ} {x : Vec d}
    (h : Stored B A x) :
    Stored (B+readerBits E d) (A+amplitudeBits E d 2) (chosenBits T I sm x K) := by
  unfold chosenBits RepairExecutionWork.selected
  split
  · have eqn : (fun i : Fin d => (Vector.ofFn x)[i])=x := funext fun i => Vector.getElem_ofFn i.isLt
    rw [eqn]
    exact h.widen (Nat.le_add_right B _) (Nat.le_add_right A _)
  · exact rebase_stored T unit I 2 sm h

/-- A protected state in the original solver, with its cached comparison
grid in the trial callback. Each continuation uses the actual sign decision. -/
def ProductionVisits {E d : ℕ} (T : KernelSnap.ZMatrix E d)
    (cells : AlgorithmArithmetic.InitialCentral.SparseNewton.Entries E d)
    (same : KernelSnap.rational T=AlgorithmArithmetic.InitialCentral.SparseNewton.matrix cells)
    (unit : ∀ e j, |T e j|≤1) (x : Vec d)
    (can : ∃ z, (KernelSnap.rational T).mulVec x=(KernelSnap.rational T).mulVec z ∧ ∀ i, 0≤z i)
    (t : ℕ) (I : Finset (Fin d)) (a : Vec d) : Prop := by
  let K := StrongFeasibility.scale E d 1
  have sm (e j) : |T e j|≤2 := (unit e j).trans (by norm_num)
  have scale : 1+d*SignReader.height E d 2 ≤ K := by dsimp [K,StrongFeasibility.scale]; omega
  have pos : 0<K := RepairSchedule.scale_pos E d 2
  have hoff : d*((E+1).factorial*((E+1)*2^2+1)^(E+1))≤K := by dsimp [K,StrongFeasibility.scale]; omega
  have kernel : KernelSnap.factor E 2≤K := by dsimp [K,StrongFeasibility.scale]; omega
  refine Visits T 2 sm x K (by exact_mod_cast scale) (fun J y eq ep =>
    RepairWithAuxiliary.runWith T cells same (RepairComparisonGrid.repairAuxiliary cells) 2 K
      (by decide) sm pos hoff kernel J y ep ?_) t I a
  obtain ⟨z,aff,nn⟩ := can
  exact ⟨z,eq.trans aff,fun i _ => nn i⟩

theorem production_iff {E d : ℕ} (T : KernelSnap.ZMatrix E d) cells same unit x can
    (t : ℕ) (I : Finset (Fin d)) (a : Vec d) :
    ProductionVisits T cells same unit x can t I a ↔ RoundedVisits T cells same 1 unit x can t I a := by
  unfold ProductionVisits
  rw [RepairComparisonGrid.repairAuxiliary_eq]
  rfl

/-- The anchor here includes the actual materialized RHS vector used by
the initial sign solve. Matrix identities and feasibility are propositional. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) :=
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let T := SparseCoefficients.compact hn f
  let b := fun i => (rhsTable G c i:ℚ)
  let x := coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value
  let K := StrongFeasibility.scale (rowCount G) (colCount G) 1
  ∀ same unit feasible t I a, ProductionVisits T.coeff T.cells same unit x feasible t I a →
    Stage T.coeff (fun e i => (unit e i).trans (by norm_num)) I a K (RepairRound.grid (colCount G) K) W



open private cast_rhs from Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend

/-- The physical signed preimage supplies a first visit, for the concrete
matrix and positive terminal arities. -/
theorem actual_start (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
    let T := SparseCoefficients.compact hn f
    let b := fun i => (rhsTable G c i:ℚ)
    let x := coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value
    ∃ same unit can, ProductionVisits T.coeff T.cells same unit x can 0 Finset.univ x := by
  let label := (OptimizedPricing.RoundedGridReply.original hn hm c).1
  let T := SparseCoefficients.compact hn label.val
  let b := fun i => (rhsTable G c i:ℚ)
  have eqC : T.coeff=CompactTightSystem.matrix hn label.val := SparseCoefficients.compact_coeff hn label.val
  have same : KernelSnap.rational T.coeff=AlgorithmArithmetic.InitialCentral.SparseNewton.matrix T.cells := by
    rw [eqC]; exact (SparseCoefficients.compact_matrix hn label.val).symm
  have unit (e i) : |T.coeff e i|≤1 := eqC ▸ entry_bound hn label.val _ _
  have read : coordinates (Vector.ofFn b) = b := funext fun i => Vector.getElem_ofFn i.isLt
  obtain ⟨z,nn,aff⟩ := feasible hn hm c label.val label.property
  have rhs : (KernelSnap.rational T.coeff).mulVec z = coordinates (Vector.ofFn b) := by
    rw [read,eqC]
    simpa only [b,rhsTable,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,cast_rhs] using aff
  have image := SignReader.signedAnchor_spec T.coeff 1 unit (coordinates (Vector.ofFn b)) ⟨z,rhs⟩
  refine ⟨same,unit,⟨z,image.trans rhs.symm,nn⟩,?_⟩
  exact Visits.start

private theorem start_stored (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let E := rowCount G
    let d := colCount G
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
    let T := SparseCoefficients.compact hn f
    let b := fun i => (rhsTable G c i:ℚ)
    let x := coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value
    Stored (CompactRecoveryBits.weightBits E d 0) (CompactRecoveryBits.weightBits E d (Finset.univ.sup c).size) x := by
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let T := SparseCoefficients.compact hn f
  have unit (e j) : |T.coeff e j|≤1 := (SparseCoefficients.compact_coeff hn f) ▸ entry_bound hn f _ _
  let b := fun i => (rhsTable G c i:ℚ)
  have read : coordinates (Vector.ofFn b) = b := funext fun i => Vector.getElem_ofFn i.isLt
  dsimp only
  change Stored _ _ (coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value)
  rw [read]
  apply signed_start T.coeff unit (rhsTable G c)
  intro i
  simp only [rhsTable,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,CompactTightRead.rhs]
  cases (rowNumber G).symm i with
  | inl e => exact (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
  | inr j => exact Nat.zero_le _


private def reserve (W U : ℕ) := 10*(W+1)+10*(U+3)^2

private theorem stage {E d : ℕ} (T : KernelSnap.ZMatrix E d) (unit : ∀ e i, |T e i|≤1)
    (I : Finset (Fin d)) (sm : ∀ e i, |T e i|≤2) (x : Vec d) (K Q W U B A : ℕ)
    (state : Stored B A x) (bb : B≤W) (ba : A≤W)
    (rd : 0<d → readerBits E d≤W) (amp : 0<d → amplitudeBits E d 2≤W)
    (ks : K.size≤U) (qs : Q.size≤U) :
    Stage T sm I x K Q (reserve W U) := by
  have klen : Nat.clog 2 (2*Q+1) ≤ Q.size+2 := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    have := Nat.lt_size_self Q
    rw [pow_add]; norm_num; omega
  have last : (Nat.clog 2 (2*Q+1)+1)*Nat.clog 2 (2*Q+1)≤(U+3)^2 := by
    rw [pow_two]; apply Nat.mul_le_mul <;> omega
  have quad : U+3≤(U+3)^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) _
  have scale : 2+K.size+(A+B) ≤ reserve W U := by unfold reserve; omega
  obtain ⟨D,dp,db,h⟩ := state
  have guard := RepairStateBits.selection_fits I x K D A B h dp db
  refine ⟨fun i => (h.fits dp db i).widen (by omega),guard.1.widen (by omega),
    guard.2.1.widen (by omega),guard.2.2.widen scale,?_⟩
  intro i
  have positive : 0<d := Nat.zero_lt_of_lt i.isLt
  have read := rd positive
  have magnitude := amp positive
  let a := chosenBits T I sm x K
  obtain ⟨F,fp,fb,aBounds⟩ := chosen_stored T unit I sm K (show Stored B A x from ⟨D,dp,db,h⟩)
  let Z := A+amplitudeBits E d 2
  let D' := B+readerBits E d
  have fitting := RepairStateBits.prepare_trace Q K I a Z D' F aBounds fp fb i
  let rawBits := RepairStateBits.meshArgumentBits Z D' K Q
  have full : rawBits+(Nat.clog 2 (2*Q+1)+1)*Nat.clog 2 (2*Q+1)+Nat.clog 2 (2*Q+1)≤reserve W U := by
    dsimp only [rawBits,Z,D',RepairStateBits.meshArgumentBits,reserve]; omega
  have low : Q.size+((Z+D')+(K.size+(Z+D')))+1 ≤ rawBits := by
    dsimp only [rawBits,RepairStateBits.meshArgumentBits]; omega
  refine ⟨(aBounds.fits fp fb i).widen (by omega),fitting.1.widen (by omega),
    fitting.2.1.widen (by omega),fitting.2.2.1.widen (by omega),fitting.2.2.2.1.widen (by omega),?_⟩
  exact fun z mem => (fitting.2.2.2.2.1 z mem).widen full


open private precision_width from Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

private theorem physical (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W U : ℕ)
    (fw : let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
      let T := SparseCoefficients.compact hn f
      2*InputPolynomial.repairWidth G T.cells.length (Finset.univ.sup c).size+1 ≤ W)
    (fu : (RepairSchedule.precision (rowCount G) (colCount G) 2).size≤U) :
    Registers hn hm c (reserve W U) := by
  let E := rowCount G
  let d := colCount G
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let T := SparseCoefficients.compact hn f
  let b := fun e => (rhsTable G c e:ℚ)
  let x := coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value
  let K := StrongFeasibility.scale E d 1
  let Q := RepairRound.grid d K
  let L := RepairNewtonBits.graphTrialBits E d T.cells.length 0 2
  let cap := (Finset.univ.sup c).size
  let B := denominatorBits E d T.cells.length
  let A := magnitudeBits E d T.cells.length cap
  change 2*InputPolynomial.repairWidth G T.cells.length cap+1≤W at fw
  have Bbound : B≤W := calc
    _ ≤ B+d*SupportPivotBits.denStep E d := Nat.le_add_right ..
    _ ≤ InputPolynomial.repairWidth G T.cells.length cap := le_max_left .. 
    _ ≤ W := by omega
  have Abound : A≤W := calc
    _ ≤ A+d*SupportPivotBits.magStep E d := Nat.le_add_right ..
    _ ≤ InputPolynomial.repairWidth G T.cells.length cap := le_max_right ..
    _ ≤ W := by omega
  have kpos : 0<K := RepairSchedule.scale_pos E d 2
  have kq : K ≤ Q := by
    change K ≤ 64*(d+1)^2*K^3*(32*(d+1)*K^3+1)
    have h : K≤K^3 := Nat.le_self_pow (by decide : (3:ℕ)≠0) K
    exact (h.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Registers
  dsimp only
  intro same unit feasible t I y visit
  have start := start_stored hn hm c
  have ⟨count,st⟩ := rounded_visited_stored T.coeff unit T.cells same 1 unit x feasible 0
    (RepairNewtonBits.compact_entries hn f) start ((production_iff ..).mp visit)
  have steps : t≤d := by omega
  apply stage T.coeff unit I _ y K Q W U B A
  · apply st.widen
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ steps) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ steps) _
  · exact Bbound
  · exact Abound
  · intro positive
    have h : readerBits E d≤denIncrement E d 1 L := Nat.le_add_right ..
    exact ((h.trans (Nat.le_mul_of_pos_left _ positive)).trans (Nat.le_add_left ..)).trans Bbound
  · intro positive
    have h : amplitudeBits E d 2≤magIncrement E d 1 L := Nat.le_add_right ..
    exact ((h.trans (Nat.le_mul_of_pos_left _ positive)).trans (Nat.le_add_left ..)).trans Abound
  · exact (Nat.size_le_size kq).trans fu
  · exact fu

theorem Registers.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {v w : ℕ}
    (h : Registers hn hm c v) (le : v≤w) : Registers hn hm c w := by
  unfold Registers at *
  dsimp only at *
  intro same unit feasible t I y visit
  have b := h same unit feasible t I y visit
  refine ⟨fun i => (b.current i).widen le,b.error.widen le,b.magnitude.widen le,b.comparison.widen le,?_⟩
  intro i
  obtain ⟨a,s,r,c,v,rest⟩ := b.query i
  exact ⟨a.widen le,s.widen le,r.widen le,c.widen le,v.widen le,fun z mem => (rest z mem).widen le⟩


open private Bounded const add mul pow from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

private theorem reserve_poly (C k : ℕ) :
    ∃ D j : ℕ, ∀ N : ℕ, 0<N → reserve (C*N^k) (800003*N^3)≤D*N^j := by
  let s := fun i : ℕ => i+1
  have pos (i) : 0<s i := Nat.zero_lt_succ _
  have size : Bounded s s := ⟨1,1,fun i => by simp⟩
  have w := mul (const C (s:=s)) (pow k size)
  have u := mul (const 800003 (s:=s)) (pow 3 size)
  have bound : Bounded s (fun i => reserve (C*(s i)^k) (800003*(s i)^3)) := by
    unfold reserve
    exact add pos (mul (const 10) (add pos w (const 1))) (mul (const 10) (pow 2 (add pos u (const 3))))
  obtain ⟨D,j,all⟩ := bound
  refine ⟨D,j,fun N hn => ?_⟩
  have h := all (N-1)
  have eqn : s (N-1)=N := by unfold s; omega
  simpa only [eqn] using h

/-- A single original-input bound for every stage of the sign-selection
and query-normalization loops on the two physical capacity inputs. -/
theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      Registers hn hm c (C*(InputPolynomial.input G c)^k) ∧
      Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,poly⟩ := InputPolynomial.full_polynomial
  obtain ⟨D,j,all⟩ := reserve_poly C k
  refine ⟨D,j,?_⟩
  intro n m G hn hm c
  let N := InputPolynomial.input G c
  have pos : 0<N := by dsimp [N,InputPolynomial.input]; omega
  have qbound : (RepairSchedule.precision (rowCount G) (colCount G) 2).size ≤ 800003*N^3 := by
    have h := precision_width G c
    change _≤800003*N^3 at h; omega
  have one (t : Fin G.nE → ℕ) (cap : (Finset.univ.sup t).size ≤ (Finset.univ.sup c).size+1) :
      Registers hn hm t (D*N^j) := by
    apply Registers.mono _ (all N pos)
    apply physical hn hm t (C*N^k) (800003*N^3) _ qbound
    dsimp only
    exact (le_max_left ..).trans (poly G c _ _ (SparseCoefficients.compact_length hn _) cap)
  exact ⟨one c (Nat.le_add_right ..),one _ (InputPolynomial.doubled_bits c)⟩

end Multiflow.DoubleClique.SignInputStates
