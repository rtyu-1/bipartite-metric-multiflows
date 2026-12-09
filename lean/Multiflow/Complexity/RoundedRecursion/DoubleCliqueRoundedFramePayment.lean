import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm

/-! The charge for splitting a rounded warm frame uses the sum of the
individual connected callbacks. The cut and the scores of the frozen pieces
pay for the final row restoration. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm
open GeneratorAssembly AlgorithmArithmeticSparse BridgeMassOrder BridgeTreeCredit
open PersistentForkLoop FrozenEdgeArchive ForkGridPhase LiveCore ScopedFrozenBins MixedMeasuredFrame
variable {n m : ℕ}

def unitPrice (n m S : ℕ) :=
  max (ScopedWarm.unitPrice S) (RoundedPositiveCalls.visitBudget n m S+RoundedPositiveCalls.allowance n m S)

private theorem local_fee (split : Bool) (D E cut parts len : ℕ) (dim : E≤D) (rows : len≤23*E+2) :
    ScopedFrozenBins.Rounded.localFrame n m split 2 D E cut parts+len≤(4+parts+cut)*unitPrice n m D := by
  let sq := (D+20)^2
  let p := unitPrice n m D
  have quad : D^2≤sq := Nat.pow_le_pow_left (by omega : D≤D+20) 2
  have one : 1≤sq := Nat.one_le_pow _ _ (by omega : 0<D+20)
  have d : D≤sq := (Nat.le_add_right D 20).trans (by dsimp only [sq]; simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<D+20) (by decide : 1≤2))
  have enough : 1024*sq≤p :=
    (by dsimp only [sq,ScopedWarm.unitPrice]; omega : 1024*sq≤ScopedWarm.unitPrice D).trans (le_max_left ..)
  have rounded : RoundedPositiveCalls.allowance n m D≤p :=
    (Nat.le_add_left _ _).trans (le_max_right ..)
  have v : ScopedFrozenBins.Rounded.price n m split D≤p := by
    cases split <;> simp only [ScopedFrozenBins.Rounded.price,Bool.false_eq_true,if_false,if_true] <;> omega
  have pieces := Nat.mul_le_mul_right parts (show 48*D^2+2≤p by omega)
  have cuts := Nat.mul_le_mul_right cut (show 2≤p by omega)
  change ScopedFrozenBins.Rounded.price n m split D+82*D^2+48*D^2*parts+22*2*E+2*parts+2*cut+2+len≤(4+parts+cut)*p
  nlinarith only [v,pieces,cuts,rows,dim,d,enough,one,quad]

/-- The compact input selected after the warm steps, including the exact
continuation invoked there and the overhead paid before its rows return. -/
def WarmPayment (G : Network n m) (c : Fin G.nE→ℕ) (pn : 0<n) (pm : 0<m)
    (S q ops : ℕ) (leaves : Leaves n m (ForkTagPotential.mass G c) (score G c)) : Prop :=
  ∃ (H : Network n m) (d : Fin H.nE→ℕ) (base : ℕ) (old : FrozenInput H d base)
    (mass : ForkTagPotential.mass H d≤ForkTagPotential.mass G c) (cap : score H d≤score G c),
    1+H.nV+H.nE≤S ∧ old.cut.Nodup ∧
    ops≤(3*q+16*(score G c-score H d+old.cut.length+1))*unitPrice n m S+
      (MixedMeasuredFrame.Rounded.finish pn pm G c leaves H d base old mass cap).2

/-- Combine the measured warm overhead with the actual split into components
and with each reached callback's charge. -/
theorem work (G : Network n m) (c : Fin G.nE→ℕ) (pn : 0<n) (pm : 0<m)
    (S q ops : ℕ) (leaves : Leaves n m (ForkTagPotential.mass G c) (score G c))
    (seen : WarmPayment G c pn pm S q ops leaves)
    (b A K : ℕ) (rank : score G c≤b) (scale : 32*unitPrice n m S≤A*localPrice b) (coef : 4*A≤K)
    (leavesPaid : ∀ H d value old lower lowerScore, score H d≤b →
      PaidScore (leaves H d value old lower lowerScore) (LeafPrice A K b) S) :
    ops≤MixedTreeCredit.potential K A b q := by
  obtain ⟨H,d,value,old,lower,edgeCap,dim,nd,body⟩ := seen
  let bsRun := ScopedFrozenBins.Rounded.runWithinScore pn pm (by decide : 0<2) H d value old (leaves H d value old lower edgeCap)
  let p := localPrice b
  let u := unitPrice n m S
  let delta := b-score H d
  let cut := old.cut.length
  have hscore := edgeCap.trans rank
  obtain ⟨split,bs,dist,spread,_,len,fees⟩ := ScopedFrozenBins.Rounded.run_score_envelope pn pm (by decide : 0<2)
    H d value old (leaves H d value old lower edgeCap) (LeafPrice A K b) S
    (leavesPaid H d value old lower edgeCap hscore) dim
  let count := bs.length
  let total := (bs.map LeafBill.score).sum
  let children := (bs.map LeafBill.ops).sum
  let inactive := ((bs.filter LeafBill.frozen).map LeafBill.score).sum
  have pack : total≤score H d := dist.totalScore
  have cover : cut ≤ inactive := spread nd
  have parts : bs.length≤1 ∨ ∀x∈bs,0<x.score := by
    cases h : split
    · exact Or.inl (dist.one h).le
    · exact Or.inr (dist.positive h)
  have childPay := MixedComponentBudget.gather LeafBill.score LeafBill.ops LeafBill.frozen bs b K A coef
    (pack.trans hscore) parts (fun x mem => dist.checked x mem ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨x,mem,rfl⟩)).trans (pack.trans hscore)))
  change children+A*(count+inactive)*p≤K*total*p+2*A*p at childPay
  have charge := local_fee (n:=n) (m:=m) split S H.nE old.cut.length count bsRun.value.val.length (by omega) len
  change bsRun.ops≤ScopedFrozenBins.Rounded.localFrame n m split 2 S H.nE cut count+children at fees
  change ScopedFrozenBins.Rounded.localFrame n m split 2 S H.nE cut count+bsRun.value.val.length≤(4+count+cut)*u at charge
  have gap : score G c-score H d≤delta := Nat.sub_le_sub_right rank _
  change ops≤(3*q+16*(score G c-score H d+cut+1))*u+(bsRun.ops+bsRun.value.val.length) at body
  have frame := Nat.mul_le_mul_right u (show 3*q+16*(score G c-score H d+cut+1)≤3*q+16*(delta+cut+1) by omega)
  have outer := Nat.mul_le_mul_left (q+delta+cut+count+1) scale
  have times := Nat.mul_le_mul_right u (show 3*q+16*(delta+cut+1)+(4+count+cut)≤32*(q+delta+cut+count+1) by omega)
  have aCut := Nat.mul_le_mul_right (A*p) cover
  have residual : delta+total≤b := by dsimp only [delta];omega
  have travel := Nat.mul_le_mul_right (K*p) residual
  have missing := Nat.mul_le_mul_right (delta*p) (show A≤K by omega)
  have start := Nat.mul_le_mul_right p (show 3*A≤K by omega)
  have budget_eq : budget b=(b+1)*p := by dsimp [budget,p,localPrice];ring
  change ops≤K*budget b+A*q*p
  rw [budget_eq]
  nlinarith only [body,fees,charge,frame,times,outer,childPay,aCut,travel,missing,start]

end Multiflow.DoubleClique.Island.RoundedRankedWarm
