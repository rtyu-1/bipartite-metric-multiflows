import Multiflow.Complexity.Arithmetic.DoubleCliqueConeTagGridWork
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeOutputRows
import Multiflow.Optimization.Rounding.DoubleCliqueGridReweightWork

/-! Start with the original LP, test its paths at the required denominator,
and otherwise prepare the capacity cone and solve its actual positive
generators. The reported total covers these measured phases and the inverse
color/fork reads. Other leaf and normalization costs are separate. -/
namespace Multiflow.DoubleClique.OriginalSharpPhases
open GeneratorAssembly GeneratorChannels Island SparseCapacityReduction CapacityReduction
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {n m k : ℕ} {G : Network n m}

structure Result (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  answer : GridReweight.Output G c k
  phaseOps : ℕ

def run (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (c : Fin G.nE→ℕ) (eu : InnerEuler G c) : Result G c k :=
  let cert := StrongBackendDispatch.certified G c
  let check := GridReweight.attempt hk c cert.value.val cert.value.property
  let first := cert.ops+check.ops
  match check.value with
  | some output => ⟨output,first⟩
  | none =>
    let out := ConeTagGrid.solveEuler hn hm hk leaf c eu (initial G cert.value.val)
      (check_initial G c _ cert.value.property)
    ⟨out.answer,first+out.prepareOps+out.scanOps+out.readOps+out.originalReadOps+out.finishOps+out.outputOps+out.switchOps⟩

def coefficient (k : ℕ) :=
  (161000000000000000000+(150+30*k)) + 161000000000041001213 +
  FrozenBatchRate.coefficient + 420*(k+1)*39984^3 + 64*(k+1) +
  (2+FrozenBatchRate.blockFactor)*FrozenBatchRate.coefficient + 2*(k+1) + switchCoefficient k

theorem run_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (c : Fin G.nE→ℕ) (eu : InnerEuler G c) :
    let s := 3+G.nV+G.nE
    (run hn hm hk leaf c eu).phaseOps ≤ coefficient k*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^11+32 := by
  let cert := StrongBackendDispatch.certified G c
  let check := GridReweight.attempt hk c cert.value.val cert.value.property
  let a := initial G cert.value.val
  have ok := check_initial G c _ cert.value.property
  let P := prepareCone c eu a ok
  let s := 3+G.nV+G.nE
  let N := inputSize G
  let L := 1+Nat.clog 2 s
  let W := s^4*(s.sqrt+1)*L^11
  let first := 161000000000000000000+(150+30*k)
  let init := 161000000000041001213
  let reader := 420*(k+1)*39984^3
  have ns : N≤s := by dsimp [N,s,inputSize]; omega
  have lp : 0<L := by dsimp [L]; omega
  have logs : 1+Nat.clog 2 N≤L := Nat.add_le_add_left (Nat.clog_mono_right 2 ns) 1
  have log6 : L^6≤L^11 := Nat.pow_le_pow_right lp (by decide)
  have raised : s^4*(s.sqrt+1)*L^6≤W := Nat.mul_le_mul_left _ log6
  have early := GridReweight.original_work (by omega : 0<n) (by omega : 0<m) hk G c
  change cert.ops+check.ops≤first*s^4*(s.sqrt+1)*L^6+16 at early
  have initCost := initial_positive_cone_work (by omega : 0<n) (by omega : 0<m) c eu
  change cert.ops+P.ops≤ init*s^4*(s.sqrt+1)*L^6+16 at initCost
  have early' : cert.ops+check.ops≤first*W+16 := by
    rw [show first*s^4*(s.sqrt+1)*L^6=first*(s^4*(s.sqrt+1)*L^6) by ring] at early
    exact early.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ raised) 16)
  have prep : P.ops≤ init*W+16 := by
    rw [show init*s^4*(s.sqrt+1)*L^6=init*(s^4*(s.sqrt+1)*L^6) by ring] at initCost
    exact (Nat.le_add_left _ _).trans (initCost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ raised) 16))
  let t := ConeTagGrid.assemble (S:=P.setup.value) hn hm hk leaf P.generators (admissible a ok)
  obtain ⟨scan,read⟩ := ConeTagGrid.assemble_work (S:=P.setup.value) hn hm hk leaf P.generators (admissible a ok)
  have size : N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11≤W :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ns _) (Nat.add_le_add_right (Nat.sqrt_le_sqrt ns) _))
      (Nat.pow_le_pow_left logs _)
  have volume : N^4*(1+Nat.clog 2 N)^6≤W :=
    Nat.mul_le_mul ((Nat.pow_le_pow_left ns _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      ((Nat.pow_le_pow_left logs _).trans log6)
  have sc : t.scanOps≤FrozenBatchRate.coefficient*W := by
    exact scan.trans ((by ring : FrozenBatchRate.coefficient*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11 =
      FrozenBatchRate.coefficient*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11)) ▸ Nat.mul_le_mul_left _ size)
  have rd : t.readOps≤reader*W := by
    apply read.trans
    change (SharpUnitMethod.factor leaf*(k+1))*39984^3*N^4*(1+Nat.clog 2 N)^6 ≤ reader*W
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (SharpUnitMethod.factor_le leaf))) volume
  have last := ConeTagGrid.original_reads (S:=P.setup.value) hn hm hk leaf P.generators (admissible a ok)
  have tiny : 1+G.nV+G.nE≤s := by dsimp [s]; omega
  have dim3 : (1+G.nV+G.nE)^3≤s^4 := (Nat.pow_le_pow_left tiny _).trans
    (Nat.pow_le_pow_right (by dsimp [s]; omega) (by decide : 3≤4))
  have lg : 1+Nat.clog 2 (1+G.nV+G.nE) ≤ L^11 :=
    (Nat.add_le_add_left (Nat.clog_mono_right 2 tiny) 1).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right lp (by decide : 1≤11))
  have finalRead : t.originalReadOps≤64*(k+1)*W := by
    apply last.trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (dim3.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) lg)
  let finish := (2+FrozenBatchRate.blockFactor)*FrozenBatchRate.coefficient
  have fc : t.finishOps≤finish*W := by
    apply (ConeTagGrid.assemble_finish (S:=P.setup.value) hn hm hk leaf P.generators (admissible a ok)).trans
    calc
      _ = finish*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^11) := by dsimp only [finish,N]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ size
  have e : G.nE≤s := by dsimp [s]; omega
  have es : G.nE+1≤s := by dsimp [s]; omega
  have sp : 0<s := by omega
  have ss : s≤s^2 := by simpa only [pow_one] using Nat.pow_le_pow_right sp (by decide : 1≤2)
  have rows : ConeTagGrid.outputBudget G k≤(k+1)*s^2 := by
    unfold ConeTagGrid.outputBudget
    have h := Nat.add_le_add (e.trans ss) (Nat.mul_le_mul_left k (Nat.mul_le_mul e es))
    simpa only [pow_two,Nat.add_mul,Nat.one_mul,Nat.add_comm (s*s)] using h
  have cube : s^3≤W :=
    ((Nat.pow_le_pow_right sp (by decide : 3≤4)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos s.sqrt))).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ lp))
  have oc : t.outputOps≤2*(k+1)*W := by
    apply (ConeTagGrid.assemble_output_work (S:=P.setup.value) hn hm hk leaf P.generators (admissible a ok)).trans
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ e) rows).trans
      ((by ring : 2*s*((k+1)*s^2)=2*(k+1)*s^3) ▸ Nat.mul_le_mul_left _ cube)
  have switches := ConeTagGrid.assemble_switch (S:=P.setup.value) hn hm hk leaf P.generators (admissible a ok)
  have sw : t.switchOps≤switchCoefficient k*W := by
    apply switches.trans
    have lift : (1+Nat.clog 2 N)^10≤L^11 :=
      (Nat.pow_le_pow_left logs 10).trans (Nat.pow_le_pow_right lp (by decide))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((Nat.pow_le_pow_left ns _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) lift)
  change _ ≤ coefficient k*s^4*(s.sqrt+1)*L^11+32
  rw [show coefficient k*s^4*(s.sqrt+1)*L^11=coefficient k*W by dsimp [W];ring]
  have add : coefficient k*W = first*W+init*W+FrozenBatchRate.coefficient*W+reader*W+64*(k+1)*W+finish*W+2*(k+1)*W+switchCoefficient k*W := by
    dsimp only [coefficient,first,init,reader,finish]; ring
  rw [add]
  unfold run
  dsimp only
  split
  · change cert.ops+check.ops≤_; omega
  · change cert.ops+check.ops+P.ops+t.scanOps+t.readOps+t.originalReadOps+t.finishOps+t.outputOps+t.switchOps≤_; omega

end Multiflow.DoubleClique.OriginalSharpPhases
