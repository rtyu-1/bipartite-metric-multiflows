import Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionTrace

/-! A sign round stops if the active coordinates are nonnegative. Otherwise
it repairs the selected anchor and protects the coordinate with largest
absolute value. The maximum routine scans the active list from the right.
Each step compares the candidate with the value saved on the remaining list. -/
namespace Multiflow.DoubleClique.SignSelectionReads
open Matrix SignProtection CompactTightSystem
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open private SignProtection.maximum SignProtection.Maximum.value SignProtection.Maximum.index
  SignProtection.Maximum.attained SignProtection.activeList SignProtection.selectPeak
  SignProtection.advance SignProtection.advanceWork SignProtection.Progress
  SignProtection.Progress.more SignProtection.Progress.done from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
open private SignInputStates.chosenBits from Multiflow.Complexity.Rounding.DoubleCliqueSignInputStates
variable {n m E d : ℕ} {G : Network n m}

structure Comparison (u v : ℚ) (W : ℕ) : Prop where
  left : Fits W u
  right : Fits W v
  crossLeft : |u.num*(v.den:ℤ)| ≤ (2:ℤ)^(2*W)
  crossRight : |v.num*(u.den:ℤ)| ≤ (2:ℤ)^(2*W)

private theorem comparison {u v : ℚ} {W : ℕ} (fu : Fits W u) (fv : Fits W v) : Comparison u v W := by
  have cross (x y : ℚ) (a : Fits W x) (b : Fits W y) : |x.num*(y.den:ℤ)|≤(2:ℤ)^(2*W) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),two_mul,pow_add]
    exact mul_le_mul a.1 (by exact_mod_cast b.2) (Int.natCast_nonneg _) (by positivity)
  exact ⟨fu,fv,cross u v fu fv,cross v u fv fu⟩

private theorem zero (W : ℕ) : Fits W (0:ℚ) :=
  (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)

private theorem abs_fits {W : ℕ} {q : ℚ} (h : Fits W q) : Fits W |q| := by
  by_cases pos : 0≤q
  · simpa only [abs_of_nonneg pos] using h
  · simpa only [abs_of_neg (lt_of_not_ge pos)] using h.opposite

private theorem maximum_fits (f : Vec d) (W : ℕ) (h : ∀ i,Fits W (f i)) (xs : List (Fin d)) :
    Fits W (SignProtection.Maximum.value (SignProtection.maximum f xs)) := by
  have attained := (SignProtection.Maximum.attained (SignProtection.maximum f xs))
  cases eq : (SignProtection.Maximum.index (SignProtection.maximum f xs)) with
  | none => rw [eq] at attained; rw [attained]; exact zero W
  | some j => rw [eq] at attained; rw [←attained.2]; exact h j

private theorem index_selected (I : Finset (Fin d)) (f : Vec d) (pos : 0<peak I f) :
    SignProtection.Maximum.index (SignProtection.maximum f (SignProtection.activeList I)) =
      some (SignProtection.selectPeak I f pos).val := by
  dsimp only [SignProtection.selectPeak]
  split <;> rename_i idx
  · have p := SignProtection.Maximum.attained (SignProtection.maximum f (SignProtection.activeList I))
    rw [idx] at p
    exact (pos.ne' p).elim
  · exact idx

/-- Both operands and the saved winning value at every comparison, including
ties and candidates discarded by the scan. -/
def Scan (f : Vec d) (W : ℕ) : List (Fin d) → Prop
  | [] => Fits W (SignProtection.Maximum.value (SignProtection.maximum f []))
  | i::xs =>
    let old := SignProtection.maximum f xs
    let out := SignProtection.maximum f (i::xs)
    Comparison (SignProtection.Maximum.value old) (f i) W ∧ Fits W (SignProtection.Maximum.value out) ∧
      (SignProtection.Maximum.index out)=(if (SignProtection.Maximum.value old) < f i then some i else (SignProtection.Maximum.index old)) ∧ Scan f W xs

private theorem scan (f : Vec d) (W : ℕ) (h : ∀ i,Fits W (f i)) (xs : List (Fin d)) : Scan f W xs := by
  induction xs with
  | nil => exact maximum_fits f W h []
  | cons i xs ih =>
    refine ⟨comparison (maximum_fits f W h xs) (h i),maximum_fits f W h (i::xs),?_,ih⟩
    by_cases hit : (SignProtection.Maximum.value (SignProtection.maximum f xs)) < f i <;> simp [SignProtection.maximum,hit]

structure Reads (I : Finset (Fin d)) (z : Vec d) (W : ℕ) : Prop where
  negative : Scan (fun i => -z i) W (SignProtection.activeList I)
  absolute : Scan (fun i => |z i|) W (SignProtection.activeList I)
  zeroTest : Comparison (error I z) 0 W
  magnitude : Fits W (SignProtection.magnitude I z)
  winner : ∀ h : 0 < SignProtection.magnitude I z,
    let j := SignProtection.selectPeak I (fun i => |z i|) h
    (SignProtection.Maximum.index (SignProtection.maximum (fun i => |z i|) (SignProtection.activeList I)))=some j.val ∧
      j.val∈I ∧ |z j.val|=SignProtection.magnitude I z ∧ Fits W (z j.val)

private theorem reads (I : Finset (Fin d)) (z : Vec d) (W : ℕ) (h : ∀ i,Fits W (z i)) : Reads I z W := by
  have neg (i) := (h i).opposite
  have ab (i) := abs_fits (h i)
  refine ⟨scan _ W neg _,scan _ W ab _,comparison (maximum_fits _ W neg _) (zero W),
    maximum_fits _ W ab _,?_⟩
  intro pos
  let j := SignProtection.selectPeak I (fun i => |z i|) pos
  refine ⟨?_,j.property.1,j.property.2,h j.val⟩
  exact index_selected I _ pos

/-- The branch computed by the sign driver. On continuation its emitted
index is exactly the stored index from the absolute-value scan. -/
theorem advance_reads (C : Matrix (Fin E) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d)
    (K H : ℚ) (h0 : 0≤H) (k : 1+(d:ℚ)*H≤K) (R : Unit → Reader C I H)
    (repair : (a : Vec d) → C.mulVec a=C.mulVec x → 0<error I a → Repair C I a K (margin d K))
    (pos : 0<error I x) (hold : Protected I x (margin d K)) :
    let a := RepairExecutionWork.selected (R ()) K x
    match SignProtection.advance C I x K H h0 k R repair pos hold with
    | .done z _ _ => error I a=0 ∧ z=a
    | .more z j _ _ _ _ => ∃ (aff : C.mulVec a=C.mulVec x) (ep : 0<error I a),
       z=(repair a aff ep).point ∧ (SignProtection.Maximum.index (SignProtection.maximum (fun i => |z i|) (SignProtection.activeList I)))=some j := by
  by_cases flat : error I (RepairExecutionWork.selected (R ()) K x)=0
  · unfold SignProtection.advance SignProtection.advanceWork
    dsimp only [id]
    dsimp only [RepairExecutionWork.selected] at flat
    rw [dif_pos flat]
    exact ⟨flat,rfl⟩
  · unfold SignProtection.advance SignProtection.advanceWork
    dsimp only [id]
    dsimp only [RepairExecutionWork.selected] at flat
    rw [dif_neg flat]
    refine ⟨_,_,rfl,?_⟩
    exact index_selected I _ _

/-- Each reached state, its selected anchor (including a finishing rebase),
and the actual point returned by its repair callback have bounded scans. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) :=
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
    Reads I y W ∧ Comparison (4*(K:ℚ)*error I y) (SignProtection.magnitude I y) W ∧ Reads I a W ∧
    ∀ ep : 0<error I a, ∃ available,
      let out := RepairWithAuxiliary.runWith T.coeff T.cells same (RepairComparisonGrid.repairAuxiliary T.cells)
        2 K (by decide) sm (RepairSchedule.scale_pos E d 2) (by dsimp [K,E,d,StrongFeasibility.scale];omega)
        (by dsimp [K,E,d,StrongFeasibility.scale];omega) I a ep available
      Reads I out.point W

private theorem of_registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (W : ℕ)
    (pre : SignInputStates.Registers hn hm c W) (post : SignCorrectionTrace.Registers hn hm c W) :
    Registers hn hm c W := by
  unfold Registers
  dsimp only
  intro same unit can t I y visit
  have initial := pre same unit can t I y visit
  obtain ⟨B,U,uw,_,_,_,repair⟩ := post same unit can t I y visit
  refine ⟨reads _ _ _ initial.current,comparison initial.comparison initial.magnitude,
    reads _ _ _ (fun i => (initial.query i).1),?_⟩
  intro ep
  obtain ⟨available,result⟩ := repair ep
  obtain ⟨hq,box,can,_,_,outputs,_⟩ := result
  exact ⟨available,reads _ _ W (fun i => (outputs i).2.2.2.widen uw)⟩

theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      Registers hn hm c (C*(InputPolynomial.input G c)^k) ∧
      Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨A,j,start⟩ := SignInputStates.both
  obtain ⟨B,l,correct⟩ := SignCorrectionTrace.both
  refine ⟨A+B,max j l,?_⟩
  intro n m G hn hm c
  let N := InputPolynomial.input G c
  have pos : 0<N := by unfold N InputPolynomial.input;omega
  have s : A*N^j≤(A+B)*N^(max j l) := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right pos (le_max_left ..))
  have r : B*N^l≤(A+B)*N^(max j l) := Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right pos (le_max_right ..))
  exact ⟨of_registers hn hm c _ ((start hn hm c).1.mono s) ((correct hn hm c).1.mono r),
    of_registers hn hm _ _ ((start hn hm c).2.mono s) ((correct hn hm c).2.mono r)⟩
end Multiflow.DoubleClique.SignSelectionReads
