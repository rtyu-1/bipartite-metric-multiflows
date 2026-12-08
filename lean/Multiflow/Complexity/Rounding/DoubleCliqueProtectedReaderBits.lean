import Multiflow.Complexity.Rounding.DoubleCliqueSignedAnchorBits
import Multiflow.Complexity.Rounding.DoubleCliqueRepairTrialPointBits
import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightRead
import Multiflow.Complexity.Registers.DoubleCliqueSupportTableBits

/-! A change of basis in compact sign repair is linear in the old point.
Both least-squares readers clear denominators with factors fixed by their
integer matrices. Consequently an old denominator enters the new one once. -/

namespace Multiflow.DoubleClique.ProtectedReaderBits

open Matrix Finset KernelSnap SignProtection RepairStateBits
open Multiflow.AlgorithmArithmeticCG (coordinates)
open private Multiflow.DoubleClique.SignReader.extract
  Multiflow.DoubleClique.SignReader.extract_spec
  Multiflow.DoubleClique.SignReader.protectedColumns from Multiflow.Complexity.Rounding.DoubleCliqueSignReader
open private Multiflow.DoubleClique.RepairStateBits.plus
  Multiflow.DoubleClique.RepairStateBits.times from Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits
open private Multiflow.DoubleClique.SignProtection.Reader.U
  Multiflow.DoubleClique.SignProtection.Reader.height
  Multiflow.DoubleClique.SignProtection.rebase_eq from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection

variable {E d : ℕ}
private abbrev applyReader (C : ZMatrix E d) (v : Fin E → ℚ) :=
  coordinates (SignReader.signedAnchor C v).value

private theorem clears {z : ℚ} {a t : ℤ} (ht : t ≠ 0) (eq : (t:ℚ)*z = a) :
    z.den ∣ t.natAbs := by
  have h : z = Rat.divInt a t := by
    rw [Rat.divInt_eq_div,eq_div_iff (by exact_mod_cast ht : (t:ℚ)≠0),mul_comm]
    exact eq
  rw [h]
  exact Int.natCast_dvd.mp (Rat.den_dvd _ _)

private theorem sum_den {ι : Type*} (s : Finset ι) (f : ι → ℚ) (D : ℕ)
    (div : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Multiflow.DoubleClique.RepairStateBits.plus (div i (mem_insert_self ..))
      (ih (fun j hj => div j (mem_insert_of_mem hj)))

private theorem int_mat_den (C : ZMatrix E d) (y : Fin d → ℚ) (D : ℕ)
    (h : ∀ j, (y j).den ∣ D) (e : Fin E) : ((rational C).mulVec y e).den ∣ D := by
  apply sum_den _ _ D
  intro j _
  have b := Multiflow.DoubleClique.RepairStateBits.times (dvd_refl ((C e j :ℚ).den)) (h j)
  simpa [rational] using b

def extractBits (E d : ℕ) := E * CompactRecoveryBits.weightBits E d 0

/-- One matrix-dependent denominator works for every right-hand side.
Its construction applies the existing integer readout bound just to the
standard coordinate vectors and then uses linearity for arbitrary inputs. -/
private theorem extract_factor (C : ZMatrix E d) (unit : ∀ i j, |C i j|≤1) :
    ∃ S : ℕ, 0<S ∧ S ≤ 2^(extractBits E d) ∧
      ∀ (y : Fin E → ℚ) (D : ℕ), (∀ i, (y i).den ∣ D) →
        ∀ j, (applyReader C y j).den ∣ D*S := by
  obtain ⟨U,act,_,_,_⟩ := Multiflow.DoubleClique.SignReader.extract_spec C 1 (by exact_mod_cast unit)
  let basis (e : Fin E) (i : Fin E) : ℕ := if i=e then 1 else 0
  have col (e : Fin E) : (fun i => (basis e i : ℚ)) = Pi.single e 1 := by
    funext i; by_cases h : i=e <;> simp [basis,h,Pi.single_apply]
  have each (e : Fin E) : ∃ S : ℕ, 0<S ∧ S ≤ 2^(CompactRecoveryBits.weightBits E d 0) ∧
      ∀ j, (U j e).den ∣ S := by
    obtain ⟨t,tn,tb,h⟩ := SignedAnchorBits.signed_anchor_common C unit (basis e) 0
      (fun i => by by_cases eq : i=e <;> simp [basis,eq])
    refine ⟨t.natAbs, Int.natAbs_pos.mpr tn,?_,?_⟩
    · exact_mod_cast (by simpa only [Int.natCast_natAbs] using tb :
        (t.natAbs:ℤ) ≤ 2^CompactRecoveryBits.weightBits E d 0)
    · intro j
      obtain ⟨z,eq,_⟩ := h j
      change (t:ℚ)*applyReader C _ j = (z:ℚ) at eq
      have ux : applyReader C (fun i => (basis e i:ℚ)) = U.col e := by
        rw [show applyReader C _ = U.mulVec (fun i => (basis e i : ℚ)) from act _,col,Matrix.mulVec_single_one]
        rfl
      rw [ux] at eq
      exact clears tn eq
  choose S pos bound share using each
  let T := ∏ e, S e
  have up : T ≤ 2^(extractBits E d) := by
    calc
      T ≤ ∏ _e : Fin E, 2^CompactRecoveryBits.weightBits E d 0 := Finset.prod_le_prod' fun e _ => bound e
      _ = _ := by simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul,extractBits]; rw [Nat.mul_comm]
  refine ⟨T,Finset.prod_pos (fun i _ => pos i),up,?_⟩
  intro y D hy j
  rw [show applyReader C y = U.mulVec y from act y]
  apply sum_den _ _ (D*T)
  intro i _
  rw [Nat.mul_comm D T]
  exact Multiflow.DoubleClique.RepairStateBits.times
    ((share i j).trans (Finset.dvd_prod_of_mem S (Finset.mem_univ i))) (hy i)

def readerBits (E d : ℕ) := extractBits E d + extractBits E d

/-- Both passes of the protected-first reader. Its residual shares the
denominator of the first pass, including when the input is already rational. -/
theorem read_factor (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (I : Finset (Fin d)) :
    ∃ T : ℕ, 0<T ∧ T ≤ 2^(readerBits E d) ∧
      ∀ (y : Fin E → ℚ) (D : ℕ), (∀ i, (y i).den ∣ D) →
        ∀ j : Fin d, (coordinates (SignReader.readWork C I y).value j).den ∣ D*T := by
  let P := Multiflow.DoubleClique.SignReader.protectedColumns C I
  have hp (e j) : |P e j| ≤ 1 := by by_cases h : j∈I <;>
    simp [P,Multiflow.DoubleClique.SignReader.protectedColumns,h,unit]
  obtain ⟨S,Spos,SB,first⟩ := extract_factor P hp
  obtain ⟨V,Vpos,VB,second⟩ := extract_factor C unit
  refine ⟨S*V,Nat.mul_pos Spos Vpos,(Nat.mul_le_mul SB VB).trans_eq (pow_add ..).symm,?_⟩
  intro y D hy j
  have read : coordinates (Vector.ofFn y) = y := funext fun i => Vector.getElem_ofFn i.isLt
  let a := applyReader P y
  let residual := y - (rational C).mulVec a
  have ha := first y D hy
  have hr (e : Fin E) : (residual e).den ∣ D*S := by
    change (y e-(rational C).mulVec a e).den ∣ _
    rw [sub_eq_add_neg]
    exact Multiflow.DoubleClique.RepairStateBits.plus ((hy e).trans (dvd_mul_right D S))
      (by simpa using int_mat_den C a (D*S) ha e)
  have hb := second residual (D*S) hr
  have result : coordinates (SignReader.readWork C I y).value =
      a + applyReader C residual := by
    have vread (f : Fin E → ℚ) : coordinates (Vector.ofFn f) = f := funext fun e => Vector.getElem_ofFn e.isLt
    funext i
    simp only [SignReader.readWork,read,Fin.getElem_fin,Vector.getElem_ofFn,vread,coordinates]
    rfl
  rw [result,←Nat.mul_assoc]
  exact Multiflow.DoubleClique.RepairStateBits.plus ((ha j).trans (dvd_mul_right _ _)) (hb j)


def amplitudeBits (E d M : ℕ) := (2+d*SignReader.height E d M).size

/-- An actual protected pivot adds a graph-dependent amount to both the
old log denominator and log amplitude. Its cost in bits is additive even
if many active coordinates share a large denominator. -/
theorem rebase_growth (C : ZMatrix E d) (unit : ∀ e j, |C e j| ≤ 1)
    (I : Finset (Fin d)) (M : ℕ) (small : ∀ e j, |C e j|≤M) :
    ∃ T : ℕ, 0<T ∧ T ≤ 2^(readerBits E d) ∧
      ∀ (x : Vec d) (D A : ℕ), Bound D A x →
        Bound (D*T) (A+amplitudeBits E d M) (rebase (SignReader.build C I M small) x) := by
  obtain ⟨T,pos,size,read⟩ := read_factor C unit I
  refine ⟨T,pos,size,?_⟩
  intro x D A hx
  let R := SignReader.build C I M small
  let H := SignReader.height E d M
  let y := (rational C).mulVec (masked I x)
  have mask (i) : (masked I x i).den ∣ D := by
    by_cases hi : i∈I <;> simp [masked,hi,hx.common]
  have ys := int_mat_den C (masked I x) D mask
  have us := read y D ys
  constructor
  · intro j
    have eq : rebase R x j = x j - masked I x j + coordinates (SignReader.readWork C I y).value j := by
      simp only [rebase,rebaseTable,R,SignReader.build_apply,Fin.getElem_fin,Vector.getElem_ofFn]
      rfl
    rw [eq,sub_eq_add_neg]
    exact Multiflow.DoubleClique.RepairStateBits.plus
      ((Multiflow.DoubleClique.RepairStateBits.plus (hx.common j) (by simpa using mask j)).trans (dvd_mul_right D T))
      (us j)
  · intro j
    have mag : magnitude I x ≤ (2:ℚ)^A := peak_le (by positivity) (fun i _ => hx.magnitude i)
    have move := rebase_motion R (Nat.cast_nonneg _) x j
    have hh : (0:ℚ) ≤ 1+d*H := by positivity
    have travel : |rebase R x j-x j| ≤ (1+(d:ℚ)*H)*2^A := move.trans (mul_le_mul_of_nonneg_left mag hh)
    have top : (2+(d:ℚ)*H) ≤ (2:ℚ)^(amplitudeBits E d M) := by
      exact_mod_cast (Nat.lt_size_self (2+d*H)).le
    have old := hx.magnitude j
    calc
      |rebase R x j| = |(rebase R x j-x j)+x j| := by rw [sub_add_cancel]
      _ ≤ (1+(d:ℚ)*H)*2^A+2^A := (abs_add_le ..).trans (add_le_add travel old)
      _ = (2+(d:ℚ)*H)*2^A := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right top (by positivity : (0:ℚ) ≤ 2^A)).trans_eq
        (by rw [mul_comm,pow_add])

/-- A common positive denominator of at most B bits of exponent and a
separate uniform magnitude bound. -/
def Stored (B A : ℕ) (v : Vec d) : Prop := ∃ D : ℕ, 0<D ∧ D≤2^B ∧ Bound D A v

theorem Stored.widen {B A T L : ℕ} {x : Vec d} (h : Stored B A x)
    (hb : B≤T) (ha : A≤L) : Stored T L x := by
  obtain ⟨D,pos,den,coord⟩ := h
  refine ⟨D,pos,den.trans (Nat.pow_le_pow_right (by decide) hb),coord.common,?_⟩
  exact fun i => (coord.magnitude i).trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)

theorem rebase_stored (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1)
    (I : Finset (Fin d)) (M : ℕ) (small : ∀ e j, |C e j|≤M)
    {B A : ℕ} {x : Vec d} (state : Stored B A x) :
    Stored (B+readerBits E d) (A+amplitudeBits E d M) (rebase (SignReader.build C I M small) x) := by
  obtain ⟨D,dp,db,hx⟩ := state
  obtain ⟨T,tp,tb,nxt⟩ := rebase_growth C unit I M small
  exact ⟨D*T,Nat.mul_pos dp tp,(Nat.mul_le_mul db tb).trans_eq (pow_add ..).symm,nxt x D A hx⟩


open private Progress Progress.done Progress.more advance advanceWork drive from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection

private def pointAfter {C : Matrix (Fin E) (Fin d) ℚ} {I : Finset (Fin d)} {x L} :
    Progress C I x L → Vec d
  | .done z _ _ => z
  | .more z _ _ _ _ _ => z

set_option maxRecDepth 4096 in
/-- The wide branch keeps the old anchor. The narrow branch performs exactly
one protected read. If a sign repair is needed it uses this same chosen anchor. -/
private theorem advance_property (C : Matrix (Fin E) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d)
    (K H : ℚ) (h0 : 0≤H) (scale : 1+(d:ℚ)*H ≤ K) (R : Unit → Reader C I H)
    (repair : (a : Vec d) → C.mulVec a=C.mulVec x → 0<error I a → Repair C I a K (margin d K))
    (pos : 0<error I x) (hold : Protected I x (margin d K))
    (P : Vec d → Prop) (wide : P x) (narrow : P (rebase (R ()) x))
    (step : ∀ a ha ep, (a=x ∨ a=rebase (R ()) x) → P (repair a ha ep).point) :
    P (pointAfter (advance C I x K H h0 scale R repair pos hold)) := by
  let pre : Multiflow.AlgorithmArithmeticCG.BoundedWork (Vector ℚ d) 0 :=
    if 4*K*error I x < magnitude I x then ⟨Vector.ofFn x,0,le_rfl⟩ else ⟨rebaseTable (R ()) x,0,le_rfl⟩
  let a := fun i : Fin d => pre.value[i]
  have which : a=x ∨ a=rebase (R ()) x := by
    by_cases h : 4*K*error I x < magnitude I x
    · exact Or.inl (funext fun i => by simp [a,pre,h])
    · exact Or.inr (funext fun i => by simp [a,pre,rebase,h])
  unfold advance advanceWork
  dsimp only [id]
  split <;> rename_i branch <;> dsimp only [id] <;> split
  · simpa only [pointAfter,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta] using wide
  · exact step a _ _ which
  · exact narrow
  · exact step a _ _ which

private theorem pivot_stored (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (M : ℕ)
    (sm : ∀ e j, |C e j|≤M) (I : Finset (Fin d)) (x : Vec d) (K : ℚ)
    (scale : 1+(d:ℚ)*SignReader.height E d M ≤ K)
    (repair : (a : Vec d) → (rational C).mulVec a = (rational C).mulVec x → 0<error I a →
      Repair (rational C) I a K (margin d K)) (pos : 0<error I x) (hold : Protected I x (margin d K))
    (S L : ℕ) (growth : ∀ a eq ep B A, Stored B A a → Stored (B+S) (A+L) (repair a eq ep).point)
    {B A : ℕ} (start : Stored B A x) :
    let next := advance (rational C) I x K _ (Nat.cast_nonneg _) scale (fun _ => SignReader.build C I M sm)
      repair pos hold
    Stored (B+(readerBits E d+S)) (A+(amplitudeBits E d M+L)) (pointAfter next) := by
  have rb := rebase_stored C unit I M sm start
  apply advance_property _ I x K _ (Nat.cast_nonneg _) scale (fun _ => SignReader.build C I M sm) repair pos hold (Stored (B+(readerBits E d+S)) (A+(amplitudeBits E d M+L)))
  · exact start.widen (Nat.le_add_right ..) (Nat.le_add_right ..)
  · exact rb.widen (by omega) (by omega)
  · intro a eq ep which
    have pre : Stored (B+readerBits E d) (A+amplitudeBits E d M) a := which.elim
      (fun h => h ▸ start.widen (Nat.le_add_right ..) (Nat.le_add_right ..)) (fun h => h ▸ rb)
    simpa only [Nat.add_assoc] using growth a eq ep _ _ pre

/-- A state along the very same sign-protection trajectory. The continuation
constructor requires the actual advance function to select this coordinate
and return this particular point. -/
inductive Visits (C : ZMatrix E d) (M : ℕ) (sm : ∀ e j, |C e j|≤M) (x₀ : Vec d)
    (K : ℚ) (scale : 1+(d:ℚ)*SignReader.height E d M ≤ K)
    (repair : ∀ I a, (rational C).mulVec a=(rational C).mulVec x₀ → 0<error I a →
      Repair (rational C) I a K (margin d K)) : ℕ → Finset (Fin d) → Vec d → Prop where
  | start : Visits C M sm x₀ K scale repair 0 univ x₀
  | next {steps I x} (prior : Visits C M sm x₀ K scale repair steps I x)
      (eqn : (rational C).mulVec x=(rational C).mulVec x₀) (pos : 0<error I x)
      (hold : Protected I x (margin d K)) (z : Vec d) (j : Fin d) (mem : j∈I)
      (aff : (rational C).mulVec z = (rational C).mulVec x)
      (half : 2*error (I.erase j) z ≤ error I x) (retained : Protected (I.erase j) z (margin d K))
      (decision : advance (rational C) I x K _ (Nat.cast_nonneg _) scale (fun _ => SignReader.build C I M sm)
        (fun a h ep => repair I a (h.trans eqn) ep) pos hold = Progress.more z j mem aff half retained) :
      Visits C M sm x₀ K scale repair (steps+1) (I.erase j) z

theorem visited_stored (C : ZMatrix E d) (M : ℕ) (sm : ∀ e j, |C e j|≤M)
    (unit : ∀ e j, |C e j|≤1) (x₀ : Vec d) (K : ℚ) (scale : 1+(d:ℚ)*SignReader.height E d M ≤ K)
    (repair : ∀ I a, (rational C).mulVec a=(rational C).mulVec x₀ → 0<error I a →
      Repair (rational C) I a K (margin d K)) (S L : ℕ)
    (growth : ∀ I a eq pos B A, Stored B A a → Stored (B+S) (A+L) (repair I a eq pos).point)
    {B A steps I x} (initial : Stored B A x₀) (visited : Visits C M sm x₀ K scale repair steps I x) :
    I.card+steps=d ∧ Stored (B+steps*(readerBits E d+S)) (A+steps*(amplitudeBits E d M+L)) x := by
  induction visited with
  | start => simpa using initial
  | @next t J y prior eqn pos hold z j mem aff half retained decision ih =>
    have p := pivot_stored C unit M sm J y K scale (fun a h ep => repair J a (h.trans eqn) ep) pos hold S L
      (fun a h ep => growth J a (h.trans eqn) ep) ih.2
    dsimp only at p
    rw [decision] at p
    refine ⟨by have := card_erase_add_one mem; omega,?_⟩
    simpa only [pointAfter,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using p

set_option maxRecDepth 4096 in
/-- Propagation through the actual finite sign-protection recursion, including
the early stop and the final round that only rebases. -/
private theorem drive_stored (C : ZMatrix E d) (M : ℕ) (sm : ∀ e j, |C e j|≤M)
    (unit : ∀ e j, |C e j|≤1) (b : Vec E) (K : ℚ)
    (scale : 1+(d:ℚ)*SignReader.height E d M ≤ K)
    (repair : ∀ I a, (rational C).mulVec a=b → 0<error I a →
      Repair (rational C) I a K (margin d K)) (S L : ℕ)
    (growth : ∀ I a eq pos B A, Stored B A a → Stored (B+S) (A+L) (repair I a eq pos).point)
    (fuel : ℕ) (I : Finset (Fin d)) (room : I.card≤fuel) (x : Vec d)
    (eqn : (rational C).mulVec x=b) (hold : Protected I x (margin d K))
    (B A : ℕ) (start : Stored B A x) :
    let ans := drive (rational C) b K (SignReader.height E d M) (Nat.cast_nonneg _)
      scale (fun J => SignReader.build C J M sm) repair fuel I room x eqn hold
    Stored (B+ans.rounds*(readerBits E d+S)) (A+ans.rounds*(amplitudeBits E d M+L)) ans.point := by
  induction fuel generalizing I x B A with
  | zero =>
    have empty : I=∅ := Finset.card_eq_zero.mp (by omega)
    subst I
    have ze : error ∅ x=0 := (peak_nn _ _).antisymm' (peak_le le_rfl (by simp))
    unfold drive
    simp only [dif_pos ze, Nat.zero_mul, Nat.add_zero]
    exact start
  | succ f ih =>
    let R := fun _ : Unit => SignReader.build C I M sm
    let S' := readerBits E d+S
    let L' := amplitudeBits E d M+L
    by_cases ze : error I x=0
    · unfold drive
      simpa only [dif_pos ze,Nat.zero_mul,Nat.add_zero] using start
    · have pos := lt_of_le_of_ne (peak_nn I (fun j=> -x j)) (Ne.symm ze)
      let repairAt := fun (a : Vec d) (aff : (rational C).mulVec a=(rational C).mulVec x) (ep : 0<error I a) =>
        repair I a (aff.trans eqn) ep
      let next := advance (rational C) I x K _ (Nat.cast_nonneg _) scale R repairAt pos hold
      have state : Stored (B+S') (A+L') (pointAfter next) :=
        pivot_stored C unit M sm I x K scale repairAt pos hold S L
          (fun a h ep => growth I a (h.trans eqn) ep) start
      unfold drive
      simp only [dif_neg ze]
      cases h : next with
      | done z aff nn =>
        rw [h] at state
        dsimp only [next,R,repairAt] at h
        rw [h]
        simpa only [Nat.one_mul,pointAfter] using state
      | more z j mem aff half retained =>
        rw [h] at state
        dsimp only [next,R,repairAt] at h
        rw [h]
        let nxt := ih (I.erase j) (by have := Finset.card_erase_lt_of_mem mem; omega)
          z (aff.trans eqn) retained (B+S') (A+L') state
        simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,S',L'] using nxt


open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton (Entries matrix)
open Multiflow.AlgorithmArithmeticCG (Fits)
open private Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary

/-- Width expected of the trial oracle only on the real integer mesh
constructed by the current compact system. -/
def TrialBound (C : ZMatrix E d) (cells : Entries E d) (same : rational C = matrix cells)
    (oracle : RepairWithAuxiliary.Oracle cells) (M L : ℕ) : Prop :=
  let K := StrongFeasibility.scale E d M
  let Q := RepairRound.grid d K
  ∀ q hQ qb hf, (∀ i, (q i).den ∣ Q) → ∀ j : Fin d, Fits L
    (Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same oracle q Q hQ qb hf).point[j]

def denIncrement (E d M L : ℕ) :=
  readerBits E d+d*RepairStateBits.snapBits E d (M+1).size L

def magIncrement (E d M L : ℕ) :=
  amplitudeBits E d (M+1)+((StrongFeasibility.scale E d M).size + RepairStateBits.snapBits E d (M+1).size L + 1)

set_option maxRecDepth 4096 in
/-- The bit budget grows linearly with the number of rounds actually taken.
Zero error stops the real driver immediately; a zero-error rebased anchor
finishes without consulting the trial oracle. -/
theorem solve_stored (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (cells : Entries E d)
    (same : rational C = matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (x : Vec d)
    (feasible : ∃ z, (rational C).mulVec x=(rational C).mulVec z ∧ ∀ i, 0≤z i)
    (oracle : RepairWithAuxiliary.Oracle cells) (L : ℕ) (testBits : TrialBound C cells same oracle M L)
    (B A : ℕ) (start : Stored B A x) :
    let ans := RepairWithAuxiliary.solve C cells same M small x feasible oracle
    Stored (B+ans.rounds*denIncrement E d M L) (A+ans.rounds*magIncrement E d M L) ans.point := by
  let K := StrongFeasibility.scale E d M
  let Z := RepairStateBits.snapBits E d (M+1).size L
  let S := d*Z
  let P := K.size+Z+1
  have sm (e j) : |C e j|≤M+1 := (small e j).trans (by exact_mod_cast Nat.le_succ M)
  have pos : 0<K := by dsimp [K,StrongFeasibility.scale]; omega
  have hoff : d*((E+1).factorial*((E+1)*(M+1)^2+1)^(E+1)) ≤ K := by dsimp [K,StrongFeasibility.scale]; omega
  have kernel : KernelSnap.factor E (M+1) ≤ K := by dsimp [K,StrongFeasibility.scale]; omega
  unfold RepairWithAuxiliary.solve SignProtection.solve
  dsimp only
  apply drive_stored C (M+1) sm unit _ _ _ _ S P _ d Finset.univ _ x _ _ B A start
  intro I a eq ep B' A' pre
  obtain ⟨D,dp,db,coords⟩ := pre
  have available : ∃ y : Vec d, (rational C).mulVec a=(rational C).mulVec y ∧ ∀ i∈I, 0≤y i := by
    obtain ⟨y,aff,nn⟩ := feasible
    exact ⟨y,eq.trans aff, fun i _ => nn i⟩
  obtain ⟨T,tp,tb,update⟩ := RepairStateBits.auxiliary_growth C cells same oracle (M+1) K
    (by omega) sm pos hoff kernel I a ep available D A' L coords testBits
  exact ⟨D*T,Nat.mul_pos dp tp,(Nat.mul_le_mul db tb).trans_eq (pow_add ..).symm,
    by simpa only [P,Nat.add_assoc] using update⟩

theorem signed_start (C : ZMatrix E d) (unit : ∀ i j, |C i j|≤1) (b : Fin E → ℕ)
    (L : ℕ) (hb : ∀ e, b e ≤ 2^L) :
    Stored (CompactRecoveryBits.weightBits E d 0) (CompactRecoveryBits.weightBits E d L)
      (coordinates (SignReader.signedAnchor C (fun e => (b e:ℚ))).value) := by
  obtain ⟨t,nz,size,each⟩ := SignedAnchorBits.signed_anchor_common C unit b L hb
  have tp := Int.natAbs_pos.mpr nz
  refine ⟨t.natAbs,tp,?_,?_,?_⟩
  · exact_mod_cast (by simpa only [Int.natCast_natAbs] using size :
      (t.natAbs:ℤ) ≤ 2^CompactRecoveryBits.weightBits E d 0)
  · intro j
    obtain ⟨z,eq,_⟩ := each j
    exact clears nz eq
  · intro j
    obtain ⟨z,eq,sz⟩ := each j
    have h := congrArg abs eq
    rw [abs_mul] at h
    have one : (1:ℚ) ≤ |(t:ℚ)| := by exact_mod_cast (show (1:ℤ) ≤ |t| by have := abs_pos.mpr nz; omega)
    exact (le_mul_of_one_le_left (abs_nonneg _) one).trans (h.le.trans (by exact_mod_cast sz))

set_option maxRecDepth 4096 in
/-- Start with the signed anchor computed from the actual nonnegative RHS.
Repeated sign repair incurs no product of old bit widths. -/
theorem solveRhs_stored (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (cells : Entries E d)
    (same : rational C = matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (b : Fin E → ℕ)
    (feasible : ∃ z, (rational C).mulVec z=(fun e => (b e:ℚ)) ∧ ∀ i, 0≤z i)
    (oracle : RepairWithAuxiliary.Oracle cells) (L : ℕ) (testBits : TrialBound C cells same oracle M L)
    (A : ℕ) (hb : ∀ e, b e ≤ 2^A) :
    let ans := RepairWithAuxiliary.solveRhs C cells same M small (fun e => (b e:ℚ)) feasible oracle
    Stored (CompactRecoveryBits.weightBits E d 0+d*denIncrement E d M L)
      (CompactRecoveryBits.weightBits E d A+d*magIncrement E d M L) ans.point := by
  let y := fun e => (b e:ℚ)
  let input := Vector.ofFn y
  let x := coordinates (SignReader.signedAnchor C (coordinates input)).value
  have read : coordinates input = y := funext fun i => Vector.getElem_ofFn i.isLt
  have fit : Stored (CompactRecoveryBits.weightBits E d 0) (CompactRecoveryBits.weightBits E d A) x := by
    dsimp only [x]
    rw [read]
    exact signed_start C unit b A hb
  have ok : ∃ z, (rational C).mulVec x = (rational C).mulVec z ∧ ∀ i, 0≤z i := by
    obtain ⟨z,hz,nn⟩ := feasible
    have affine := SignReader.signedAnchor_spec C M small (coordinates input) ⟨z,hz.trans read.symm⟩
    exact ⟨z,affine.trans (read.trans hz.symm),nn⟩
  let out := RepairWithAuxiliary.solve C cells same M small x ok oracle
  have h := solve_stored C unit cells same M small x ok oracle L testBits _ _ fit
  exact h.widen (Nat.add_le_add_left (Nat.mul_le_mul_right _ out.rounds_le) _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ out.rounds_le) _)


/-- Specializing to the actual rounded phase-I oracle discharges the trial
hypothesis at every stage. The protected reader uses M+1 in its mesh. -/
theorem rounded_rhs_stored (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (cells : Entries E d)
    (same : rational C = matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (b : Fin E → ℕ)
    (feasible : ∃ z, (rational C).mulVec z=(fun e => (b e:ℚ)) ∧ ∀ i, 0≤z i)
    (H : ℕ) (mat : RepairNewtonBits.EntryFits cells H) (A : ℕ) (hb : ∀ e, b e ≤ 2^A) :
    let L := RepairNewtonBits.graphTrialBits E d cells.length H (M+1)
    let ans := RepairWithAuxiliary.solveRhs C cells same M small (fun e => (b e:ℚ)) feasible
      (RoundedRepairPhase.repairAuxiliary cells)
    Stored (CompactRecoveryBits.weightBits E d 0+d*denIncrement E d M L)
      (CompactRecoveryBits.weightBits E d A+d*magIncrement E d M L) ans.point := by
  apply solveRhs_stored C unit cells same M small b feasible _ _ _ A hb
  intro q pos hr feasible qden j
  exact RepairNewtonBits.graph_trial_fits C cells same H mat (M+1) q pos hr feasible qden j

/-- A prefix of sign protection using exactly the callback installed by
the rounded compact solver. Proofs of feasibility supply the callback's
domain and have no influence on its arithmetic. -/
def RoundedVisits (C : ZMatrix E d) (cells : Entries E d) (same : rational C = matrix cells)
    (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (x : Vec d)
    (feasible : ∃ z, (rational C).mulVec x=(rational C).mulVec z ∧ ∀ i, 0≤z i)
    (steps : ℕ) (I : Finset (Fin d)) (a : Vec d) : Prop := by
  let K := StrongFeasibility.scale E d M
  have sm (e j) : |C e j|≤M+1 := (small e j).trans (by exact_mod_cast Nat.le_succ M)
  have scale : 1+d*SignReader.height E d (M+1) ≤ K := by dsimp [K,StrongFeasibility.scale]; omega
  have pos : 0<K := by dsimp [K,StrongFeasibility.scale]; omega
  have hoff : d*((E+1).factorial*((E+1)*(M+1)^2+1)^(E+1)) ≤ K := by dsimp [K,StrongFeasibility.scale]; omega
  have kernel : KernelSnap.factor E (M+1) ≤ K := by dsimp [K,StrongFeasibility.scale]; omega
  refine Visits C (M+1) sm x K (by exact_mod_cast scale) (fun J y eq ep =>
    RepairWithAuxiliary.runWith C cells same (RoundedRepairPhase.repairAuxiliary cells)
      (M+1) K (by omega) sm pos hoff kernel J y ep ?_) steps I a
  obtain ⟨z,aff,nn⟩ := feasible
  exact ⟨z,eq.trans aff,fun i _ => nn i⟩

/-- Every reached protected set loses one index per pivot. Every actually
stored coordinate has a polynomial common-denominator and magnitude bound
at that prefix, with no premise on the result of an auxiliary query. -/
theorem rounded_visited_stored (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (cells : Entries E d)
    (same : rational C = matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (x : Vec d)
    (feasible : ∃ z, (rational C).mulVec x=(rational C).mulVec z ∧ ∀ i, 0≤z i)
    (H : ℕ) (mat : RepairNewtonBits.EntryFits cells H) {B A steps I a} (start : Stored B A x)
    (visited : RoundedVisits C cells same M small x feasible steps I a) :
    let L := RepairNewtonBits.graphTrialBits E d cells.length H (M+1)
    I.card+steps=d ∧ Stored (B+steps*denIncrement E d M L) (A+steps*magIncrement E d M L) a := by
  let K := StrongFeasibility.scale E d M
  let L := RepairNewtonBits.graphTrialBits E d cells.length H (M+1)
  let Z := RepairStateBits.snapBits E d (M+1).size L
  let P := K.size+Z+1
  unfold RoundedVisits at visited
  apply visited_stored C (M+1) _ unit x K _ _ (d*Z) P _ start visited
  intro J y eq ep B' A' pre
  obtain ⟨D,dp,db,coords⟩ := pre
  have available : ∃ z : Vec d, (rational C).mulVec y=(rational C).mulVec z ∧ ∀ i∈J, 0≤z i := by
    obtain ⟨z,aff,nn⟩ := feasible
    exact ⟨z,eq.trans aff, fun i _ => nn i⟩
  obtain ⟨T,tp,tb,update⟩ := RepairStateBits.auxiliary_growth C cells same
    (RoundedRepairPhase.repairAuxiliary cells) (M+1) K (by omega)
    (fun e j => (small e j).trans (by exact_mod_cast Nat.le_succ M))
    (by dsimp [K,StrongFeasibility.scale]; omega) (by dsimp [K,StrongFeasibility.scale]; omega)
    (by dsimp [K,StrongFeasibility.scale]; omega) J y ep available D A' L coords
    (fun q hQ qb hf qden j => RepairNewtonBits.graph_trial_fits C cells same H mat (M+1) q hQ qb hf qden j)
  exact ⟨D*T,Nat.mul_pos dp tp,(Nat.mul_le_mul db tb).trans_eq (pow_add ..).symm,
    by simpa only [P,Nat.add_assoc] using update⟩

/-- The concrete vector consumed by the support-compression stage. The RHS
is the materialized capacity table and the sparse integer entries come from
the label minimizing the original capacities. -/
theorem physical_repair_bits {n p : ℕ} {G : Network n p} (hn : 0<n)
    (c : Fin G.nE → ℕ) (f : Island.Pinned G)
    (t : SparseCoefficients.Table (CompactTightSystem.rowCount G) (CompactTightSystem.colCount G))
    (stored : t = SparseCoefficients.compact hn f)
    (same : rational t.coeff = matrix t.cells) (small : ∀ e j, |t.coeff e j| ≤ 1)
    (feasible : ∃ z, (rational t.coeff).mulVec z =
      (fun i : Fin (CompactTightSystem.rowCount G) => ((Vector.ofFn (CompactTightRead.rhs G c))[i]:ℚ)) ∧ ∀ i, 0≤z i) :
    let E := CompactTightSystem.rowCount G
    let d := CompactTightSystem.colCount G
    let L := RepairNewtonBits.graphTrialBits E d t.cells.length 0 2
    let capBits := (Finset.univ.sup c).size
    let ans := RepairWithAuxiliary.solveRhs t.coeff t.cells same 1 small
      (fun i : Fin E => ((Vector.ofFn (CompactTightRead.rhs G c))[i]:ℚ)) feasible
      (RoundedRepairPhase.repairAuxiliary t.cells)
    Stored (CompactRecoveryBits.weightBits E d 0+d*denIncrement E d 1 L)
      (CompactRecoveryBits.weightBits E d capBits+d*magIncrement E d 1 L) ans.point := by
  have cap (e : Fin G.nE) : c e ≤ 2^(Finset.univ.sup c).size :=
    (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
  have rhs (e : Fin (CompactTightSystem.rowCount G)) :
      (Vector.ofFn (CompactTightRead.rhs G c))[e] ≤ 2^(Finset.univ.sup c).size := by
    simp only [Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,CompactTightRead.rhs]
    cases (CompactTightSystem.rowNumber G).symm e with
    | inl e => exact cap e
    | inr e => exact Nat.zero_le _
  exact rounded_rhs_stored t.coeff small t.cells same 1 small _ feasible 0
    (stored ▸ RepairNewtonBits.compact_entries hn f) _ rhs

open Multiflow.AlgorithmArithmetic.InitialBox.Projection (gramTable tableProduct coefficients)
open Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis (selectWork)
open Multiflow.AlgorithmArithmeticCG.TraceBits (Input)
open private gram_input coeff_fits from Multiflow.Optimization.Rounding.DoubleCliqueRepairAffineRounding
open private expand expand_at expand_off from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis
open private sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits

private abbrev selected (C : ZMatrix E d) := (selectWork (rational C) (Function.Embedding.refl (Fin E))).value

/-- Arithmetic in one independent-column read, from selection to expansion
back to all coordinates. The Gram input certificate bounds every CG state
and the field operations of every active CG step. -/
structure ExtractTrace (C : ZMatrix E d) (y : Vec E) (Y : ℕ) : Prop where
  elimination : SupportTableBits.During (List.ofFn C) (SupportTableBits.stepBits E d)
  gram : let U := (selected C).directions
         Input (tableProduct (gramTable U)) (U.transpose*U).mulVecLin (U.transpose*U)
           (Vector.ofFn (U.transpose *ᵥ y)) (RepairAffineRounding.gramBits E (selected C).rank 0 Y)
  output : ∀ j, Fits (RepairAffineRounding.coefficientBits E (selected C).rank 0 Y) (applyReader C y j)

theorem extract_trace (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1)
    (y : Vec E) (Y : ℕ) (inputs : ∀ e, Fits Y (y e)) : ExtractTrace C y Y := by
  let S := selected C
  have mat (e j) : Fits 0 (S.directions e j) := by
    rw [S.entry]
    exact int_fits _ 0 (by simpa using unit e (S.selected j))
  constructor
  · exact (SupportTableBits.selected_table_trace C unit (Function.Embedding.refl (Fin E))).2
  · exact gram_input S.directions S.independent y 0 Y mat inputs
  · intro j
    let z := coordinates (coefficients S.directions y).value
    change Fits _ (coordinates (Vector.ofFn (expand S.selected z)) j)
    change Fits _ ((Vector.ofFn (expand S.selected z))[j.val])
    rw [Vector.getElem_ofFn]
    by_cases hit : ∃ i, S.selected i=j
    · obtain ⟨i,rfl⟩ := hit
      rw [expand_at]
      exact coeff_fits S.directions S.independent y 0 Y mat inputs i
    · rw [expand_off _ _ _ (fun i h => hit ⟨i,h⟩)]
      exact (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)

/-- Both column reads in the narrow branch, including the residual passed
from the first solve to the second one. The premise bounds only the current
protected point, already controlled at every prefix by rounded_visited_stored. -/
theorem rebase_internal_trace (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1)
    (I : Finset (Fin d)) {x : Vec d} {B A : ℕ} (old : Stored B A x) :
    let y := (rational C).mulVec (masked I x)
    let Y := (0+(A+B)+1)*d
    let P := Multiflow.DoubleClique.SignReader.protectedColumns C I
    let u := applyReader P y
    let X := RepairAffineRounding.coefficientBits E (selected P).rank 0 Y
    let r := y-(rational C).mulVec u
    let R := Y+((0+X+1)*d)+1
    (∀ e, Fits Y (y e)) ∧ ExtractTrace P y Y ∧ (∀ e, Fits R (r e)) ∧ ExtractTrace C r R := by
  obtain ⟨D,dp,db,hx⟩ := old
  let x' := masked I x
  let y := (rational C).mulVec x'
  let P := Multiflow.DoubleClique.SignReader.protectedColumns C I
  let Y := (0+(A+B)+1)*d
  let u := applyReader P y
  let X := RepairAffineRounding.coefficientBits E (selected P).rank 0 Y
  have mask (i) : Fits (A+B) (x' i) := by
    by_cases h : i∈I
    · simpa only [x',masked,if_pos h] using hx.fits dp db i
    · simpa only [x',masked,if_neg h] using (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le (A+B))
  have mat (e j) : Fits 0 (rational C e j) :=
    int_fits _ 0 (by simpa using unit e j)
  have first (e) : Fits Y (y e) := sumFits _ _
    (fun j => Fits.product (mat e j) (mask j))
  have firstTr := extract_trace P (fun e j => by by_cases h : j∈I <;>
    simp [P,Multiflow.DoubleClique.SignReader.protectedColumns,h,unit]) y Y first
  have residual (e) : Fits (Y+((0+X+1)*d)+1) (y e-(rational C).mulVec u e) := by
    rw [sub_eq_add_neg]
    exact Fits.addends (first e) (Fits.opposite (sumFits _ _
      (fun j => Fits.product (mat e j) (firstTr.output j))))
  exact ⟨first,firstTr,residual,extract_trace C unit _ _ residual⟩

end Multiflow.DoubleClique.ProtectedReaderBits
