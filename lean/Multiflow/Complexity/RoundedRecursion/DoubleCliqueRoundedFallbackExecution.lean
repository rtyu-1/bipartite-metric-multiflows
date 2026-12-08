import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedConeExecution
import Multiflow.Complexity.Registers.DoubleCliqueDenseColumnExecution
import Multiflow.Complexity.Registers.DoubleCliquePhysicalBasisInput
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedParityInput

/-! A failed grid attempt selects one parsed certificate, one completed frame
and one generator run. The same original-input polynomial bounds determinant
elimination, all dense solves, every visited cone frame and its final reads,
also when the general solver doubles the capacities. -/
namespace Multiflow.DoubleClique.RoundedFallbackExecution

open CapacityRays CapacityDecompositionBits InputPolynomial GeneratorAssembly GeneratorChannels
open RoundedConeExecution Multiflow.Algorithm.ArithmeticCone
open private assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open private weightedPiece from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun
open private capacity_bound from Multiflow.Complexity.Registers.DoubleCliqueConePivotExecution

variable {n m : ℕ} {G : Network n m}

def prepared (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :=
  let cert := RoundedOriginalSolver.certificate hn hm c
  SparseCapacityReduction.prepareCone c even (initial G cert.val) (check_initial G c cert.val cert.property)

/-- Forward and returning reads attached to each frame, including a zero-pivot run. -/
def coneReads (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :=
  let S := (prepared hn hm c even).setup.value
  depthFirst (root S)

def Selected (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) : Prop :=
  let cert := RoundedOriginalSolver.certificate hn hm c
  let a := initial G cert.val
  let ok := check_initial G c cert.val cert.property
  let P := prepared hn hm c even
  ∀ solve : ClassifiedOriginal.UnitMethod n m,
    (GridReweight.attempt (by decide : 0<2) c cert.val cert.property).value=none →
    RoundedOriginalSolver.eulerWith hn hm solve G c even =
      (assembleWith (S:=P.setup.value) solve P.generators (admissible a ok)).answer

theorem selected (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    Selected hn hm c even := by
  dsimp only [Selected]
  intro solve miss
  unfold RoundedOriginalSolver.eulerWith RoundedOriginalSolver.finish
  simp only [miss]
  rfl

private theorem elimination_mono {p u w : ℕ} {A : Matrix (Fin p) (Fin p) ℤ}
    (checked : EliminationExecution.Checked A u) (le : u≤w) : EliminationExecution.Checked A w :=
  ⟨checked.1,checked.2.1,fun op mem x hx => (checked.2.2 op mem x hx).trans le⟩

private theorem dense_mono {p u w : ℕ} {A out : Matrix (Fin p) (Fin p) ℤ}
    {rows : Fin p → Multiflow.AlgorithmArithmeticCG.Vec p} {d : ℤ}
    (checked : DenseColumnExecution.Checked A rows d out u) (le : u≤w) :
    DenseColumnExecution.Checked A rows d out w := by
  intro j order
  obtain ⟨length,reads,write⟩ := checked j order
  refine ⟨length,fun x h => (reads x h).trans le,?_⟩
  intro i
  obtain ⟨a,b,c,out⟩ := write i
  exact ⟨a.trans le,b.trans le,c.trans le,out⟩

private theorem inputs_mono {p u w : ℕ} {A : Matrix (Fin p) (Fin p) ℤ}
    {rows : Fin p → Multiflow.AlgorithmArithmeticCG.Vec p}
    (checked : DenseColumnExecution.Inputs A rows u) (le : u≤w) : DenseColumnExecution.Inputs A rows w :=
  ⟨fun i j => (checked.1 i j).trans le,fun j i => (checked.2 j i).trans le⟩

structure Checked (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) (W : ℕ) : Prop where
  carries : Selected hn hm c even
  basis : PhysicalBasisExecution.AtInput hn hm c even W
  parity : CachedParity.AtInput G W
  compactDet : EliminationExecution.Checked (EliminationExecution.certificateMatrix hn hm c) W
  compactColumns : DenseColumnExecution.Certificate hn hm c W
  compactInputs : DenseColumnExecution.CertificateInputs hn hm c W
  frameDet : EliminationExecution.Checked (EliminationExecution.frameMatrix hn hm c even) W
  frameColumns : DenseColumnExecution.Frame hn hm c even W
  frameInputs : DenseColumnExecution.FrameInputs hn hm c even W
  count : let P := prepared hn hm c even
    (frames (root P.setup.value)).length=P.generators.pivots+1
  reads : ∀x∈coneReads hn hm c even, numdenWidth x≤W
  pieces : let S := (prepared hn hm c even).setup.value
    ∀i, (weightedPiece S S.run rfl i).isSome = decide (0<S.run.b i) ∧
      numdenWidth (S.run.b i)≤W ∧ ∀j,numdenWidth (S.run.rayCoords i j)≤W

theorem Checked.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {even : InnerEuler G c}
    {u w : ℕ} (le : u≤w) (h : Checked hn hm c even u) : Checked hn hm c even w := by
  refine ⟨h.carries,PhysicalBasisExecution.AtInput.mono le h.basis,CachedParity.AtInput.mono le h.parity,
    elimination_mono h.compactDet le,dense_mono h.compactColumns le,inputs_mono h.compactInputs le,
    elimination_mono h.frameDet le,dense_mono h.frameColumns le,inputs_mono h.frameInputs le,
    h.count,fun x hx => (h.reads x hx).trans le,?_⟩
  dsimp only
  intro i
  obtain ⟨guard,weight,coords⟩ := h.pieces i
  exact ⟨guard,weight.trans le,fun j => (coords j).trans le⟩

/-- The simple bounds pay for target operands and physical generator reads.
The other cone widths come from the dyadic and rational pivot certificates. -/
private theorem simple (G : Network n m) (c : Fin G.nE → ℕ) :
    let S := input G c
    let B := (Finset.univ.sup c).size+1
    let H := G.nE*(1+Nat.clog 2 G.nE)
    B+H+H+1≤8*S^3 ∧ 4*G.nE*H+H+1≤8*S^3 := by
  let S := input G c
  let H := G.nE*(1+Nat.clog 2 G.nE)
  have pos : 0<S := by unfold S input; omega
  have e : G.nE≤S := by unfold S input; omega
  have b : (Finset.univ.sup c).size+1≤S := by unfold S input; omega
  have log : Nat.clog 2 G.nE ≤ G.nE := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  have h : H≤S^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul e (by unfold S input; omega)
  have cubic : G.nE*H≤S^3 := (Nat.mul_le_mul e h).trans_eq (by ring)
  have sq : S^2≤S^3 := Nat.pow_le_pow_right pos (by decide)
  have own : S≤S^3 := Nat.le_self_pow (by decide) _
  have one : 1≤S^3 := Nat.pow_pos pos
  dsimp only
  change _ + H + H + 1 ≤ 8*S^3 ∧ 4*G.nE*H+H+1≤8*S^3
  rw [Nat.mul_assoc]
  omega

set_option maxHeartbeats 1000000 in
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) → ∀even : InnerEuler G t,
      Checked hn hm t even (C*(input G c)^k) := by
  obtain ⟨Cd,ed,elim⟩ := EliminationExecution.original
  obtain ⟨Cc,ec,cols⟩ := DenseColumnExecution.original_with_inputs
  obtain ⟨Cb,eb,basis⟩ := PhysicalBasisExecution.original
  obtain ⟨Cp,ep,cone⟩ := ConeInputRegisters.original_pivots
  let K := max (max ed ec) (max eb (max ep 3))
  let C := Cd+Cc+Cp+Cb+8
  refine ⟨C,K,?_⟩
  intro n m hn hm G c t mode even
  let S := input G c
  let W := C*S^K
  have pos : 0<S := by unfold S input; omega
  have room (x y : ℕ) (hx : x≤C) (hy : y≤K) : x*S^y≤W :=
    Nat.mul_le_mul hx (Nat.pow_le_pow_right pos hy)
  have rd := room Cd ed (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rc := room Cc ec (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rb := room Cb eb (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rp := room Cp ep (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rs := room 8 3 (by dsimp [C]; omega) (by dsimp [K]; omega)
  obtain ⟨certDet,frameDet⟩ := elim hn hm G c t mode
  obtain ⟨certCol,certIn,framesAndInputs⟩ := cols hn hm G c t mode
  obtain ⟨frameCol,frameIn⟩ := framesAndInputs even
  let P := prepared hn hm t even
  let start := P.setup.value
  have identity := frame_count (root start)
  refine ⟨selected hn hm t even,PhysicalBasisExecution.AtInput.mono rb (basis hn hm G c t mode even),
    CachedParity.AtInput.mono rs (CachedParity.input G c),
    elimination_mono certDet rd,dense_mono certCol rc,inputs_mono certIn rc,
    elimination_mono (frameDet even) rd,dense_mono frameCol rc,inputs_mono frameIn rc,?_,?_,?_⟩
  · exact identity.trans (congrArg (·+1) P.generators.pivots_eq.symm)
  · intro x hx
    change x ∈ depthFirst (root start) at hx
    obtain ⟨v,reached,atFrame⟩ := source (root start) x hx
    have via : Visit start v.f v.b v.pool := visits start (root start) .initial v reached
    let cert := RoundedOriginalSolver.certificate hn hm t
    let a := initial G cert.val
    have height : start.f.d ≤ 2^(G.nE*(1+Nat.clog 2 G.nE)) :=
      CapacityReduction.frameReport_modulus t even a (check_initial G t cert.val cert.property)
    exact per_frame start v via (capacity_bound c t mode) height ((simple G c).1.trans rs)
      (fun large q h => (cone G hn hm c t even q mode ⟨v.f,v.b,v.pool,via,large,h⟩).trans rp) x atFrame
  · dsimp only
    intro i
    obtain ⟨ok,_,target,rays⟩ := (ConePivotExecution.original_readout hn hm G c t mode even).2 i
    let H := G.nE*(1+Nat.clog 2 G.nE)
    have add : (Finset.univ.sup c).size+1+H+1≤(Finset.univ.sup c).size+1+H+H+1 := by omega
    refine ⟨ok,target.trans (add.trans ((simple G c).1.trans rs)),
      fun j => (rays j).trans ((simple G c).2.trans rs)⟩

end Multiflow.DoubleClique.RoundedFallbackExecution
