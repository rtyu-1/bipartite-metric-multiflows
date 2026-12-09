import Multiflow.Complexity.Rounding.DoubleCliqueSignedAnchorBits
import Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

/-! The elimination table used to select independent columns is recomputed on
successive suffixes of the input rows. Each of its rows is the unique solution
of the original homogeneous equations with prescribed surviving coordinates.
This gives a bit bound without multiplying the previous pivot heights. -/
namespace Multiflow.DoubleClique.SupportTableBits

open Matrix
open Multiflow.AlgorithmArithmeticCG (Fits)
open Multiflow.AlgorithmArithmetic.InitialBox.Physical.SupportElimination
open private Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private Multiflow.AlgorithmArithmeticCG.Fits.of_rep from Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
variable {n : ℕ}

private abbrev Zrow (n : ℕ) := Fin n → ℤ
private def Qrow (a : Zrow n) : Fin n → ℚ := fun j => (a j : ℚ)
private def Qrows (rs : List (Zrow n)) := rs.map Qrow

private noncomputable def system (rs : List (Zrow n)) (T : Table n) :
    KernelSnap.ZMatrix (rs.length+n) n := by
  classical
  exact Fin.addCases (fun i => rs.get i)
    (fun j i => if T j ≠ 0 ∧ i=j then 1 else 0)

private noncomputable def rhs (rs : List (Zrow n)) (T : Table n) (i : Fin n) :
    Fin (rs.length+n) → ℕ := by
  classical
  exact Fin.addCases (fun _ => 0) (fun j => if T j ≠ 0 ∧ i=j then 1 else 0)

private theorem left (rs : List (Zrow n)) (T : Table n) (x : Fin n → ℚ) (i : Fin rs.length) :
    (KernelSnap.rational (system rs T)).mulVec x (Fin.castAdd n i) = Qrow (rs.get i) ⬝ᵥ x := by
  simp [system, KernelSnap.rational, Matrix.mulVec, dotProduct, Qrow]

private theorem right (rs : List (Zrow n)) (T : Table n) (x : Fin n → ℚ) (j : Fin n) :
    (KernelSnap.rational (system rs T)).mulVec x (Fin.natAdd rs.length j) = if T j≠0 then x j else 0 := by
  classical
  by_cases nz : T j ≠ 0 <;> simp [system, KernelSnap.rational, Matrix.mulVec, dotProduct, nz, ite_mul]

private theorem unique (rs : List (Zrow n)) :
    Function.Injective (KernelSnap.rational (system rs (table (Qrows rs)))).mulVec := by
  classical
  change Function.Injective (KernelSnap.rational (system rs (table (Qrows rs)))).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v zero
  let T := table (Qrows rs)
  have eq (j : Fin n) (live : T j ≠ 0) : v j = 0 := by
    have h := congrFun zero (Fin.natAdd rs.length j)
    rw [right] at h
    change (if T j ≠ 0 then v j else 0) = 0 at h
    simpa only [if_pos live] using h
  have fixed : v ᵥ* T = v := by
    apply table_fixes
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    have h := congrFun zero (Fin.castAdd n i)
    rw [dotProduct_comm]
    simpa only [left, Pi.zero_apply] using h
  rw [←fixed]
  funext j
  change (∑ i, v i * T i j) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : T i=0
  · simp [h]
  · simp [eq i h]

private theorem solves (rs : List (Zrow n)) (i : Fin n) :
    let T := table (Qrows rs)
    (KernelSnap.rational (system rs T)).mulVec (T i) = fun e => (rhs rs T i e : ℚ) := by
  classical
  let T := table (Qrows rs)
  funext e
  refine Fin.addCases (fun j => ?_) (fun j => ?_) e
  · rw [left, dotProduct_comm]
    have h := table_kills (Qrows rs) (Qrow (rs.get j)) (List.mem_map_of_mem (List.get_mem rs j)) i
    simpa only [rhs,Fin.addCases_left, Nat.cast_zero] using h
  · rw [right]
    by_cases nz : T j ≠ 0
    · have live : ∃ a, T j a ≠ 0 := by
        by_contra! z
        exact nz (funext z)
      simp only [if_pos nz,rhs,Fin.addCases_right]
      rw [table_survivor_column (Qrows rs) j live i]
      by_cases h : i=j <;> simp [nz,h]
    · have gone : table (Qrows rs) j = 0 := Classical.not_not.mp nz
      simp [rhs,gone]

/-- A polynomial bit budget for every row of the actual table on an arbitrary
collection of integral sparse-constraint rows with entries in {-1,0,1}. -/
def tableBits (E n : ℕ) := CompactRecoveryBits.weightBits (E+n) n 0

theorem table_fits (rs : List (Zrow n)) (small : ∀ z ∈ rs, ∀ j, |z j|≤1)
    (i j : Fin n) : Fits (tableBits rs.length n) (table (Qrows rs) i j) := by
  classical
  let T := table (Qrows rs)
  let C := system rs T
  let b := rhs rs T i
  have unit (e k) : |C e k| ≤ 1 := by
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simpa [C,system] using small (rs.get e) (List.get_mem rs e) k
    · simp [C,system]; split <;> norm_num
  have bounded (e) : b e ≤ 2^0 := by
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simp [b,rhs]
    · simp [b,rhs]; split <;> decide
  have target := solves rs i
  let a := SignReader.signedAnchor C (fun e => (b e:ℚ))
  have image : ∃ v, (KernelSnap.rational C).mulVec v = fun e => (b e:ℚ) := ⟨T i,target⟩
  have same := unique rs ((SignReader.signedAnchor_spec C 1 unit _ image).trans target.symm)
  obtain ⟨D,nz,dh,cert⟩ := SignedAnchorBits.signed_anchor_common C unit b 0 bounded
  obtain ⟨v,hv,sz⟩ := cert j
  have cell := congrFun same j
  change a.value[j] = T i j at cell
  change (D:ℚ)*a.value[j] = (v:ℚ) at hv
  rw [cell] at hv
  apply Multiflow.AlgorithmArithmeticCG.Fits.of_rep (n:=v) (d:=D) nz _ sz dh
  apply (eq_div_iff (by exact_mod_cast nz : (D:ℚ)≠0)).mpr
  exact (mul_comm ..).trans hv


/-- All scalar entries in an elimination step, including the two multiplications
performed after a successful pivot. The statement holds for every tested pivot. -/
structure StepTrace (a : Zrow n) (T : Table n) (B : ℕ) : Prop where
  product : ∀ i j, Fits B (T i j * (a j : ℚ))
  dotPrefix : ∀ i (l : List (Fin n)), l.length ≤ n →
    Fits B ((l.map fun j => T i j * (a j : ℚ)).sum)
  projected : ∀ i, Fits B ((T.mulVec (Qrow a)) i)
  pivot : ∀ i j p, let q := T.mulVec (Qrow a)
    Fits B (q p)⁻¹ ∧ Fits B ((q p)⁻¹*T p j) ∧
    Fits B (q i*((q p)⁻¹*T p j)) ∧ Fits B (T i j-q i*((q p)⁻¹*T p j))

def stepBits (m n : ℕ) :=
  let A := tableBits m n
  3*((A+2)*(n+1)+A+1)

private theorem step_trace {a : Zrow n} {T : Table n} (m : ℕ)
    (small : ∀ j, |a j| ≤ 1) (ht : ∀ i j, Fits (tableBits m n) (T i j)) :
    StepTrace a T (stepBits m n) := by
  let A := tableBits m n
  let D := (A+2)*(n+1)
  let B := stepBits m n
  have coeff (j) : Fits 0 (a j : ℚ) := by
    constructor
    · simpa using small j
    · simp
  have term (i j) : Fits A (T i j * (a j : ℚ)) := by simpa only [Nat.add_zero] using Fits.product (ht i j) (coeff j)
  have le : (A+1)*n ≤ D := Nat.mul_le_mul (by omega) (by omega)
  have dotB (i) : Fits D ((T.mulVec (Qrow a)) i) :=
    (Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (term i)).widen le
  have one : Fits 0 (1:ℚ) := by norm_num [Fits]
  refine ⟨fun i j => (term i j).widen (by dsimp only [B,stepBits,D,A]; omega), ?_,
    fun i => (dotB i).widen (by dsimp only [B,stepBits,D,A]; omega), ?_⟩
  · intro i l hl
    have h := Fits.listSum l _ A (fun j _ => term i j)
    have part := (Nat.mul_le_mul_left (A+1) hl).trans le
    exact h.widen (by dsimp only [B,stepBits,D,A] at *; omega)
  · intro i j p
    let q := T.mulVec (Qrow a)
    have inv : Fits D (q p)⁻¹ := by simpa using Fits.quotient one (dotB p)
    have mult := Fits.product inv (ht p j)
    have other := Fits.product (dotB i) mult
    have last := Fits.addends (ht i j) (Fits.opposite other)
    refine ⟨inv.widen ?_, mult.widen ?_, other.widen ?_, ?_⟩
    · dsimp only [B,stepBits,D,A]; omega
    · dsimp only [B,stepBits,D,A]; omega
    · dsimp only [B,stepBits,D,A]; omega
    · simpa only [sub_eq_add_neg] using last.widen (b := B) (by dsimp only [B,stepBits,D,A]; omega)

def During : List (Zrow n) → ℕ → Prop
  | [], _ => True
  | a::rs, B => During rs B ∧ StepTrace a (table (Qrows rs)) B

theorem during (rs : List (Zrow n)) (small : ∀ z ∈ rs, ∀ j, |z j| ≤ 1)
    (m : ℕ) (len : rs.length ≤ m) : During rs (stepBits m n) := by
  induction rs with
  | nil => trivial
  | cons a rs ih =>
    have bound := fun b (h : b∈rs) => small b (List.mem_cons_of_mem a h)
    have l : rs.length ≤ m := by simp only [List.length_cons] at len; omega
    refine ⟨ih bound l,step_trace m (small a List.mem_cons_self) (fun i j => (table_fits rs bound i j).widen ?_)⟩
    unfold tableBits CompactRecoveryBits.weightBits
    exact Nat.mul_le_mul_right _ (by omega)

/-- The rational rows physically materialized by the projected-basis reader;
the trace also covers testing a previously protected subset of the columns. -/
theorem selected_table_trace {E k : ℕ} (C : KernelSnap.ZMatrix E n)
    (small : ∀ e j, |C e j|≤1) (keep : Fin k ↪ Fin E) :
    let z := List.ofFn (fun i : Fin k => C (keep i))
    let cells := Vector.ofFn (fun i : Fin k => Vector.ofFn ((KernelSnap.rational C) (keep i)))
    let rs := List.ofFn (fun (i : Fin k) (j : Fin n) => cells[i.val][j.val])
    rs = Qrows z ∧ During z (stepBits k n) := by
  dsimp only
  constructor
  · simp [Qrows,Qrow,KernelSnap.rational,List.map_ofFn,Function.comp_def]
    rfl
  · apply during
    · intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact small _ 
    · simp

end Multiflow.DoubleClique.SupportTableBits
