import Multiflow.Complexity.Registers.DoubleCliqueOriginalRecoveryBits
import Multiflow.Complexity.Registers.DoubleCliqueRecursiveRegisterScope

/-! The explicit bit budgets for repair and recursive pricing use the
binary length of a Hoffman scale and the size of a reduced graph. Here
both budgets are bounded by fixed polynomials in the original parameters. -/
namespace Multiflow.DoubleClique.PolynomialWidths

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private def Bounded {ι : Type} (size f : ι → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ i, f i ≤ C*(size i)^k

section
variable {ι : Type} {s f g : ι → ℕ}

private theorem const (n : ℕ) : Bounded s (fun _ => n) := ⟨n,0,by simp⟩

private theorem add (positive : ∀i,0<s i) (a : Bounded s f) (b : Bounded s g) :
    Bounded s (fun i => f i+g i) := by
  obtain ⟨A,j,h⟩ := a
  obtain ⟨B,k,t⟩ := b
  refine ⟨A+B,max j k,fun i => ?_⟩
  exact (Nat.add_le_add
    ((h i).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (positive i) (le_max_left j k))))
    ((t i).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (positive i) (le_max_right j k))))).trans_eq
    (Nat.add_mul A B _).symm

private theorem mul (a : Bounded s f) (b : Bounded s g) :
    Bounded s (fun i => f i*g i) := by
  obtain ⟨A,j,h⟩ := a
  obtain ⟨B,k,t⟩ := b
  exact ⟨A*B,j+k,fun i => (Nat.mul_le_mul (h i) (t i)).trans_eq (by rw [pow_add]; ring)⟩

private theorem pow (k : ℕ) (h : Bounded s f) : Bounded s (fun i => (f i)^k) := by
  obtain ⟨A,j,h⟩ := h
  exact ⟨A^k,j*k,fun i => (Nat.pow_le_pow_left (h i) k).trans_eq (by rw [mul_pow,pow_mul])⟩

private theorem mono (h : Bounded s g) (le : ∀ i,f i≤g i) : Bounded s f := by
  obtain ⟨C,k,h⟩ := h
  exact ⟨C,k,fun i => (le i).trans (h i)⟩

private theorem bits (h : Bounded s f) : Bounded s (fun i => (f i).size) :=
  mono h (fun _ => Nat.size_le.mpr Nat.lt_two_pow_self)

private theorem sqrt (h : Bounded s f) : Bounded s (fun i => (f i).sqrt) :=
  mono h (fun _ => Nat.sqrt_le_self _)

private theorem clog (h : Bounded s f) : Bounded s (fun i => Nat.clog 2 (f i)) :=
  mono h (fun _ => (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le)

private theorem maximum (positive : ∀i,0<s i) (a : Bounded s f) (b : Bounded s g) :
    Bounded s (fun i => max (f i) (g i)) :=
  mono (add positive a b) (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

end

local macro "bound_terms" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible apply const
    | with_reducible apply add (by assumption)
    | with_reducible apply mul
    | with_reducible apply pow
    | with_reducible apply bits
    | with_reducible apply sqrt
    | with_reducible apply clog
    | with_reducible apply maximum (by assumption))

open Multiflow.AlgorithmArithmeticCG
open OptimizedPricing.RecursivePriceScope

private theorem cg_solution {ι : Type} {s d k a : ι → ℕ} (positive : ∀i,0<s i)
    (hd : Bounded s d) (hk : Bounded s k) (ha : Bounded s a) :
    Bounded s (fun i => TraceBits.solutionBits (d i) (k i) (a i)) := by
  unfold TraceBits.solutionBits
  bound_terms

private theorem cg_trace {ι : Type} {s d k a : ι → ℕ} (positive : ∀i,0<s i)
    (hd : Bounded s d) (hk : Bounded s k) (ha : Bounded s a) :
    Bounded s (fun i => TraceBits.traceBits (d i) (k i) (a i)) := by
  have sol := cg_solution positive hd hk ha
  have res : Bounded s (fun i => TraceBits.residualBits (d i) (k i) (a i)) := by
    unfold TraceBits.residualBits
    bound_terms
  have norm : Bounded s (fun i => TraceBits.normBits (d i) (k i) (a i)) := by
    unfold TraceBits.normBits
    bound_terms
  have search : Bounded s (fun i => TraceBits.searchBits (d i) (k i) (a i)) := by
    unfold TraceBits.searchBits TraceBits.increment
    bound_terms
  have prod : Bounded s (fun i => TraceBits.productBits (d i) (k i) (a i)) := by
    unfold TraceBits.productBits
    bound_terms
  have den : Bounded s (fun i => TraceBits.denominatorBits (d i) (k i) (a i)) := by
    unfold TraceBits.denominatorBits
    bound_terms
  unfold TraceBits.traceBits TraceBits.reserve
  bound_terms

/-- Every recursive leaf uses the same root-size polynomial for its CG
register budget, including degree reduction and road pairing trials. -/
theorem recursive_cg_polynomial :
    ∃ C k : ℕ, ∀ N : ℕ, cgBits (leafSpace N) ≤ C*(1+N)^k := by
  let s := fun N : ℕ => 1+N
  have positive (i) : 0<s i := by dsimp [s]; omega
  have n : Bounded s (fun N => N) := ⟨1,1,fun i => by simp [s]⟩
  have leaf : Bounded s leafSpace := by
    change Bounded s (fun N => leafSpace N)
    unfold leafSpace beforeSquare
    bound_terms
  have dim : Bounded s (fun N => lifted (leafSpace N)) := by
    unfold lifted
    bound_terms
  have state : Bounded s (fun N => stateBits (leafSpace N)) := by
    unfold stateBits
    bound_terms
  have matrix : Bounded s (fun N => matrixBits (leafSpace N)) := by
    unfold matrixBits inputBits OptimizedPricing.SparseNewton.systemBits
    bound_terms
  exact cg_trace positive dim dim matrix

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (block)
open OriginalRecoveryBits ProtectedReaderBits RepairNewtonBits
open private scale_size from Multiflow.Complexity.Registers.DoubleCliqueOriginalRecoveryBits

private theorem coefficients {ι : Type} {s E d M L : ι → ℕ} (positive : ∀i,0<s i)
    (hE : Bounded s E) (hd : Bounded s d) (hM : Bounded s M) (hL : Bounded s L) :
    Bounded s (fun i => RepairAffineRounding.coefficientBits (E i) (d i) (M i) (L i)) := by
  apply cg_solution positive hd hd
  unfold RepairAffineRounding.gramBits
  bound_terms

private theorem phase {ι : Type} {s m r len A B k N : ι → ℕ} (positive : ∀i,0<s i)
    (hm : Bounded s m) (hr : Bounded s r) (hl : Bounded s len) (hA : Bounded s A)
    (hB : Bounded s B) (hk : Bounded s k) (hN : Bounded s N) :
    Bounded s (fun i => phaseInputBits (m i) (r i) (len i) (A i) (B i) (k i) (N i)) := by
  have coeff : Bounded s (fun i => RepairAffineRounding.coefficientBits (m i) (r i)
      ((A i+1)*len i) ((6*m i+1).size+k i+1)) := by
    apply coefficients positive hm hr <;> bound_terms
  unfold phaseInputBits RepairAffineRounding.resetBits block
  bound_terms

private theorem trial {ι : Type} {s E d z : ι → ℕ} (positive : ∀i,0<s i)
    (hE : Bounded s E) (hd : Bounded s d) (hz : Bounded s z) :
    Bounded s (fun i => graphTrialBits (E i) (d i) (z i) 0 2) := by
  let S := fun i => RepairSchedule.size (E i) (d i)
  let T := fun i => RepairSchedule.logarithm (E i) (d i) 2
  let m := fun i => RepairTrial.count (E i) (d i)
  let P := fun i => 400*S i*T i+1
  let k := fun i => 12+3*(symDim (m i)+1).size+840*S i*T i
  let N := fun i => 126000*S i*((S i).sqrt+1)*T i
  have hs : Bounded s S := by dsimp only [S,RepairSchedule.size]; bound_terms
  have ht : Bounded s T := by dsimp only [T,RepairSchedule.logarithm]; bound_terms
  have hm : Bounded s m := by dsimp only [m,RepairTrial.count]; bound_terms
  have hp : Bounded s P := by dsimp only [P]; bound_terms
  have hk : Bounded s k := by dsimp only [k,symDim]; bound_terms
  have hn : Bounded s N := by dsimp only [N]; bound_terms
  have dimension : Bounded s (fun i => symDim (m i)) := by unfold symDim; bound_terms
  have anchor : Bounded s (fun i => signAnchorBits (m i) (P i)) := by
    unfold signAnchorBits RepairAffineRounding.anchorBits
    bound_terms
  have step : Bounded s (fun i => phaseInputBits (symDim (m i)) (d i+m i)
      (2*(3*d i+2*z i)+3*m i) (max 1 0) (signAnchorBits (m i) (P i)) (k i) (N i)) := by
    apply phase positive <;> bound_terms
  unfold graphTrialBits answerBits
  bound_terms


/-- All sign repairs and the following support pivots share this polynomial
in row count, column count and capacity bit length. It applies at any
sparsity up to the physical bound of three entries per column. -/
theorem recovery_polynomial :
    ∃ C k : ℕ, ∀ E d L nz : ℕ, nz≤3*d →
      max (denominatorBits E d nz+d*SupportPivotBits.denStep E d)
        (magnitudeBits E d nz L+d*SupportPivotBits.magStep E d) ≤ C*(1+E+d+L)^k := by
  let E := fun i : ℕ×ℕ×ℕ×ℕ => i.1
  let d := fun i : ℕ×ℕ×ℕ×ℕ => i.2.1
  let L := fun i : ℕ×ℕ×ℕ×ℕ => i.2.2.1
  let nz := fun i : ℕ×ℕ×ℕ×ℕ => min i.2.2.2 (3*d i)
  let s := fun i => 1+E i+d i+L i
  have positive (i) : 0<s i := by dsimp only [s]; omega
  have hE : Bounded s E := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have hd : Bounded s d := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have hL : Bounded s L := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have hz : Bounded s nz := mono (mul (const 3) hd) (fun _ => min_le_right ..)
  have ht := trial positive hE hd hz
  let R := fun i => 60*RepairSchedule.size (E i) (d i)*RepairSchedule.logarithm (E i) (d i) 2+2
  have hR : Bounded s R := by dsimp only [R,RepairSchedule.logarithm,RepairSchedule.size]; bound_terms
  have hAmp : Bounded s (fun i => amplitudeBits (E i) (d i) 2) :=
    mono hR (fun i => (scale_size (E i) (d i)).1)
  have hScale : Bounded s (fun i => (StrongFeasibility.scale (E i) (d i) 1).size) :=
    mono hR (fun i => (scale_size (E i) (d i)).2)
  let M := fun i => graphTrialBits (E i) (d i) (nz i) 0 2
  have hSnap : Bounded s (fun i => RepairStateBits.snapBits (E i) (d i) (1+1).size (M i)) := by
    have hCoeff : Bounded s (fun i => RepairAffineRounding.coefficientBits (E i) (d i) (1+1).size
          (((1+1).size+M i+1)*d i)) := by
      apply coefficients positive hE hd <;> bound_terms
    unfold RepairStateBits.snapBits
    bound_terms
  have hDen : Bounded s (fun i => denominatorBits (E i) (d i) (nz i)) := by
    unfold denominatorBits denIncrement readerBits extractBits CompactRecoveryBits.weightBits
    bound_terms
  have hMag : Bounded s (fun i => magnitudeBits (E i) (d i) (nz i) (L i)) := by
    unfold magnitudeBits magIncrement CompactRecoveryBits.weightBits
    bound_terms
  have hDir : Bounded s (fun i => SupportPivotBits.directionBits (E i) (d i)) := by
    unfold SupportPivotBits.directionBits SupportTableBits.tableBits CompactRecoveryBits.weightBits
    bound_terms
  have out : Bounded s (fun i => max
      (denominatorBits (E i) (d i) (nz i)+d i*SupportPivotBits.denStep (E i) (d i))
      (magnitudeBits (E i) (d i) (nz i) (L i)+d i*SupportPivotBits.magStep (E i) (d i))) := by
    unfold SupportPivotBits.denStep SupportPivotBits.magStep
    bound_terms
  obtain ⟨C,k,proof⟩ := out
  exact ⟨C,k,fun e r a z sparse => by simpa only [s,E,d,L,nz,min_eq_left sparse] using proof (e,r,a,z)⟩


open CompactTightSystem GeneratorChannels

/-- One polynomial in the original graph size and capacity bit length
bounds both recovery on its sparse system and CG on its generator leaves. -/
theorem original_graph_polynomial :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (L nz : ℕ), nz≤3*colCount G →
      let E := rowCount G
      let d := colCount G
      max (cgBits (leafSpace (childDimension G)))
        (max (denominatorBits E d nz+d*SupportPivotBits.denStep E d)
          (magnitudeBits E d nz L+d*SupportPivotBits.magStep E d)) ≤ C*(1+inputSize G+L)^k := by
  obtain ⟨A,j,repair⟩ := recovery_polynomial
  obtain ⟨B,k,cg⟩ := recursive_cg_polynomial
  let p := max (2*j) (3*k)
  refine ⟨A*24^j+B*3333^k,p,?_⟩
  intro n m G L nz sparse
  let S := 1+inputSize G+L
  have pos : 0<S := by dsimp only [S]; omega
  have vertices : G.nV≤S := by dsimp only [S,inputSize]; omega
  have edges : G.nE≤S := by dsimp only [S,inputSize]; omega
  have bitlog : (inputSize G).log2+1 ≤ S := by have := Nat.log2_le_self (inputSize G); dsimp only [S]; omega
  have lanes := (classCount_le_log (G:=G)).trans (Nat.mul_le_mul_left 6 bitlog)
  have left := Nat.mul_le_mul lanes vertices
  have right := Nat.mul_le_mul lanes (Nat.add_le_add edges edges)
  have square : S≤S^2 := Nat.le_self_pow (by decide) _
  have overhead : 1+L≤S := by dsimp only [S]; omega
  have dims : 1+rowCount G+colCount G+L≤24*S^2 := by
    unfold rowCount colCount
    have h1 : 6*S*S=6*S^2 := by ring
    have h2 : 6*S*(S+S)=12*S^2 := by ring
    omega
  have raw : inputSize G≤S := by dsimp only [S]; omega
  have cdim : 1+childDimension G≤3333*S^3 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 3332 raw) (Nat.pow_le_pow_left bitlog 2)
    have eqn : 3332*S*S^2=3332*S^3 := by ring
    have one : 1≤S^3 := Nat.one_le_pow _ _ pos
    unfold childDimension
    omega
  have re : _ ≤ (A*24^j)*S^p := (repair (rowCount G) (colCount G) L nz sparse).trans
    ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left dims j)).trans ((by
      rw [mul_pow,←pow_mul]; ring : A*(24*S^2)^j=(A*24^j)*S^(2*j)).le.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _)))))
  have cg' : _ ≤ (B*3333^k)*S^p := (cg (childDimension G)).trans
    ((Nat.mul_le_mul_left B (Nat.pow_le_pow_left cdim k)).trans ((by
      rw [mul_pow,←pow_mul]; ring : B*(3333*S^3)^k=(B*3333^k)*S^(3*k)).le.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _)))))
  change max _ _ ≤ (A*24^j+B*3333^k)*S^p
  rw [Nat.add_mul]
  exact max_le (cg'.trans (Nat.le_add_left ..)) (re.trans (Nat.le_add_right ..))

end Multiflow.DoubleClique.PolynomialWidths
