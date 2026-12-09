import Multiflow.Complexity.Recursion.DoubleCliqueMixedComponentBudget
import Multiflow.Complexity.Recursion.DoubleCliqueMixedWarmPayment
import Multiflow.Complexity.Recursion.DoubleCliqueScopedBinEnvelope

/-! Pay the actual warm phase, then direct peeling, all ordinary components,
and the positive-row read, using the costs of their realized continuations. -/
namespace Multiflow.DoubleClique.Island.MixedMeasuredFrame
open GeneratorAssembly AlgorithmArithmeticSparse BridgeMassOrder BridgeTreeCredit
open PersistentForkLoop FrozenEdgeArchive ForkGridPhase LiveCore ScopedFrozenBins
variable {n m : ℕ}

abbrev Leaves (n m bound roof : ℕ) :=
  ∀ (H : Network n m) (d : Fin H.nE→ℕ) (base : ℕ) (_ : FrozenInput H d base),
    ForkTagPotential.mass H d≤bound → score H d≤roof → ConnectedWithinScore n m 2 (ForkTagPotential.mass H d) (score H d)

private def finish (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (leaves : Leaves n m (ForkTagPotential.mass G c) (score G c)) :
    RankedWarm.Finish n m 2 (ForkTagPotential.mass G c) (score G c) ℕ := fun H d base old bound edgeBound =>
  let r := runWithinScore hn hm (by decide : 0<2) H d base old (leaves H d base old bound edgeBound)
  let a := r.value
  (⟨RawPaths.positiveCounts a.val,RawPaths.positiveCounts_optimal a.property,
    fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2⟩,r.ops+a.val.length)

def run (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (leaves : Leaves n m (ForkTagPotential.mass G c) (score G c)) :
    Work (UnitCleanup.Rows G c 2) :=
  let r := RankedWarm.resume hn hm (by decide) S G c vs a normal base cost cache room (finish (by omega) (by omega) G c leaves)
  ⟨r.1,ScopedWarm.frameOps S r.2.toCharges+r.2.payload⟩

def LeafPrice (A K b : ℕ) (frozen : Bool) (s w : ℕ) : Prop :=
  s≤b → if frozen then w≤A*(s+1)*localPrice b else
    w≤K*s*localPrice s+A*localPrice b

private theorem local_fee (split : Bool) (D E cut parts len : ℕ) (dim : E≤D) (rows : len≤23*E+2) :
    localFrame split 2 D E cut parts+len≤(4+parts+cut)*ScopedWarm.unitPrice D := by
  let sq := (D+20)^2
  let p := ScopedWarm.unitPrice D
  have quad : D^2≤sq := Nat.pow_le_pow_left (by omega : D≤D+20) 2
  have one : 1≤sq := Nat.one_le_pow _ _ (by omega : 0<D+20)
  have d : D≤sq := (Nat.le_add_right D 20).trans (by dsimp only [sq]; simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<D+20) (by decide : 1≤2))
  have enough : 1024*sq≤p := by dsimp only [p,ScopedWarm.unitPrice,sq];omega
  have v : price split D≤p := by
    have form : PositiveSweepWork.allowance D=ForkTagPhases.rate D := by
      unfold PositiveSweepWork.allowance ForkTagPhases.rate PersistentCost.query ForkPhaseSchedule.multiplier;ring
    cases split <;> simp only [price,Bool.false_eq_true,if_false,if_true,form,p,ScopedWarm.unitPrice] <;> omega
  have pieces := Nat.mul_le_mul_right parts (show 48*D^2+2≤p by omega)
  have cuts := Nat.mul_le_mul_right cut (show 2≤p by omega)
  change price split D+82*D^2+48*D^2*parts+22*2*E+2*parts+2*cut+2+len≤(4+parts+cut)*p
  nlinarith only [v,pieces,cuts,rows,dim,d,enough,one,quad]

theorem run_work (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m) (c : Fin G.nE→ℕ)
    (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (leaves : Leaves n m (ForkTagPotential.mass G c) (score G c))
    (b A K : ℕ) (rank : score G c≤b) (scale : 32*ScopedWarm.unitPrice S≤A*localPrice b) (coef : 4*A≤K)
    (leavesPaid : ∀ H d value old lower lowerScore, score H d≤b →
      PaidScore (leaves H d value old lower lowerScore) (LeafPrice A K b) S) :
    (run hn hm S G c vs a normal base cost cache room leaves).ops≤
      K*budget b+A*vs.length*localPrice b := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let F := finish pn pm G c leaves
  let t := (RankedWarm.resume hn hm (by decide : 0<2) S G c vs a normal base cost cache room F).2
  obtain ⟨H,d,value,old,lower,edgeCap,dim,observed,nd,lowerScore,body⟩ :=
    RankedWarm.resume_payment hn hm S G c vs a normal base cost cache room F
  let bsRun := runWithinScore pn pm (by decide : 0<2) H d value old (leaves H d value old lower edgeCap)
  let p := localPrice b
  let u := ScopedWarm.unitPrice S
  let q := vs.length
  let delta := b-score H d
  let cut := old.cut.length
  have baseFee : t.payload=bsRun.ops+bsRun.value.val.length := observed
  have hscore := lowerScore.trans rank
  obtain ⟨split,bs,dist,spread,_,len,fees⟩ := run_score_envelope pn pm (by decide : 0<2)
    H d value old (leaves H d value old lower edgeCap) (LeafPrice A K b) S
    (leavesPaid H d value old lower edgeCap hscore) dim
  let count := bs.length
  let total := (bs.map LeafBill.score).sum
  let children := (bs.map LeafBill.ops).sum
  let inactive := ((bs.filter LeafBill.frozen).map LeafBill.score).sum
  have pack : total≤score H d := dist.totalScore
  have cover : cut≤ inactive := spread nd
  have parts : bs.length≤1 ∨ ∀x∈bs,0<x.score := by
    cases h : split
    · exact Or.inl (dist.one h).le
    · exact Or.inr (dist.positive h)
  have childPay := MixedComponentBudget.gather LeafBill.score LeafBill.ops LeafBill.frozen bs b K A coef
    (pack.trans hscore) parts (fun x mem => dist.checked x mem ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨x,mem,rfl⟩)).trans (pack.trans hscore)))
  change children+A*(count+inactive)*p≤K*total*p+2*A*p at childPay
  have charge := local_fee split S H.nE old.cut.length count bsRun.value.val.length (by omega) len
  change bsRun.ops≤localFrame split 2 S H.nE cut count+children at fees
  change localFrame split 2 S H.nE cut count+bsRun.value.val.length≤(4+count+cut)*u at charge
  have gap : score G c-score H d≤delta := Nat.sub_le_sub_right rank _
  have frame : ScopedWarm.frameOps S t.toCharges≤(3*q+16*(delta+cut+1))*u :=
    body.trans (Nat.mul_le_mul_right _ (by dsimp only [delta,cut,q];omega))
  have outer := Nat.mul_le_mul_left (q+delta+cut+count+1) scale
  have times := Nat.mul_le_mul_right u (show 3*q+16*(delta+cut+1)+(4+count+cut)≤32*(q+delta+cut+count+1) by omega)
  have aCut := Nat.mul_le_mul_right (A*p) cover
  have residual : delta+total≤b := by dsimp only [delta];omega
  have travel := Nat.mul_le_mul_right (K*p) residual
  have missing := Nat.mul_le_mul_right (delta*p) (show A≤K by omega)
  have start := Nat.mul_le_mul_right p (show 3*A≤K by omega)
  have budget_eq : budget b=(b+1)*p := by dsimp [budget,p,localPrice];ring
  change ScopedWarm.frameOps S t.toCharges+t.payload≤K*budget b+A*q*p
  rw [budget_eq,baseFee]
  nlinarith only [fees,charge,frame,times,outer,childPay,aCut,travel,missing,start]

end Multiflow.DoubleClique.Island.MixedMeasuredFrame
