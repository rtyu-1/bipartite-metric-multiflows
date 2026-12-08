import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedUnitPrices
import Multiflow.Algorithm.Recursion.DoubleCliquePositiveArity
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmPayment

/-! Pay the actual mixed driver by induction on the bridge fuel. The only
recursive payments requested by a connected component are for smaller
rank and for the inherited queue length. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed

open AlgorithmArithmeticSparse OptimizedPricing GeneratorAssembly LiveCore BridgeMassOrder
open PersistentForkLoop FrozenEdgeArchive ScopedFrozenBins MixedMeasuredFrame
open BridgeGateQueue (Seed)
open private driveFrom emptyRows from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

def SolverPaid (K A rank queue : ℕ) (solve : RoundedBridge.Solver rank queue) : Prop :=
  ∀ {a b} ha hb (J : Network a b) z normal one seed rankEq width pending,
    (solve ha hb J z normal one seed rankEq width pending).ops ≤ MixedTreeCredit.potential K A rank queue

/-- Local conditions on the two actual connected readers. The empty-cut
reader can invoke a bridge continuation only with a smaller score. -/
structure LeafCosts (centers : MixedSharp.Classification) (B K A : ℕ) : Prop where
  empty : ∀ {n m} {J : Network n m} {z : Fin J.nE→ℕ} (hn : 3≤n) (hm : 3≤m) D b,
    b+1≤B → 1+J.nV+J.nE≤D → D≤20*(b+1) → score J z≤b →
    ∀ price (data : FrozenInput J z price) nd reach (empty : data.cut=[])
      (next : ∀s,s<score J z → ∀q,RoundedBridge.Solver s q),
      (∀ s (lower : s<score J z) q, SolverPaid K A s q (@next s lower q)) →
      (emptyRows (@centers) hn hm price data nd reach empty next).ops ≤
        K*score J z*BridgeTreeCredit.localPrice (score J z)+A*BridgeTreeCredit.localPrice b
  frozen : ∀ {n m} {J : Network n m} {z : Fin J.nE→ℕ} (hn : 3≤n) (hm : 3≤m) D b,
    b+1≤B → 1+J.nV+J.nE≤D → D≤20*(b+1) → score J z≤b →
    ∀ price (data : FrozenInput J z price) nd reach (nonempty : data.cut≠[]),
      (RoundedFrozenPhysical.read hn hm price data nd reach nonempty).ops ≤
        A*(score J z+1)*BridgeTreeCredit.localPrice b

/-- The exact callback charge at the warm-frame boundary. -/
abbrev WarmCosts : Prop := ∀ {n m} (hn : 3≤n) (hm : 3≤m) (G : Network n m) c
    (normal : UnitFour G c) (seed : Seed (by omega : 0<n) (by omega : 0<m) G c)
    (leaves : Leaves n m (ForkTagPotential.mass G c) (score G c)),
    let S := 1+G.nV+11*G.nE
    let r := RoundedRankedWarm.run (by omega) (by omega) S G c seed.vs (Archive.empty G c)
      normal seed.base seed.cost seed.cache (ForkTagPotential.unit_bound G c normal.1) leaves
    RoundedRankedWarm.WarmPayment G c (by omega) (by omega) S seed.vs.length r.ops leaves

set_option maxHeartbeats 800000 in
private theorem drive_work (root : GeneratorRootBits.RootCall) (centers : MixedSharp.Classification)
    (B K A : ℕ) (localCosts : LeafCosts (@centers) B K A) (warm : WarmCosts) (four : 4*A≤K)
    (scale : 32*(RoundedRankedWarm.priceCoefficient*(1+Nat.clog 2 B)^6)≤A) {N : ℕ} :
    ∀ fuel {n m} (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ)
      (normal : UnitFour G c) (seed : Seed (by omega : 0<n) (by omega : 0<m) G c)
      (short : score G c<fuel) (frame : RecursivePriceScope.Frame N G c)
      (history : RecursiveInputRegisters.FrameHistory root ⟨n,m,hn,hm,G,c,normal⟩)
      (b : ℕ), score G c≤b → b+1≤B → 1+G.nV+11*G.nE≤20*(b+1) →
      (driveFrom root (@centers) fuel hn hm G c normal seed short frame history).ops≤
        MixedTreeCredit.potential K A b seed.vs.length := by
  intro fuel
  induction fuel with
  | zero => intro n m hn hm G c normal seed short; omega
  | succ f ih =>
    intro n m hn hm G c normal seed short frame history b rank top width
    let S := 1+G.nV+11*G.nE
    let next : FrameContinuation root N f := fun {_ _} ha hb J z norm child small childFrame seen =>
      driveFrom root (@centers) f ha hb J z norm child small childFrame seen
    let leaves : Leaves n m (ForkTagPotential.mass G c) (score G c) := fun _H _d _base _old _mass lower J z price data nd reach _child below => by
      let r : Work (UnitCleanup.Rows J z 2) := if empty : data.cut=[] then
        emptyRows (@centers) hn hm price data nd reach empty (fun s smaller q =>
          bridgeNext (parent:=⟨n,m,hn,hm,G,c,normal⟩) short frame history (@next) s (smaller.trans_le (below.trans lower)) q)
        else RoundedFrozenPhysical.read hn hm price data nd reach empty
      exact ⟨⟨r.value.paths,r.value.optimal⟩,r.ops⟩
    rw [driveFrom]
    change (RoundedRankedWarm.run _ _ S G c seed.vs _ normal seed.base seed.cost seed.cache _ leaves).ops ≤ _
    have localScale : 32*RoundedRankedWarm.unitPrice n m S≤A*BridgeTreeCredit.localPrice b := by
      have h := RoundedRankedWarm.unitPrice_at G (S:=S) (by dsimp [S];omega) (b:=b) (by dsimp [S];omega) top
      exact (Nat.mul_le_mul_left 32 h).trans ((Nat.mul_assoc ..).symm.le.trans
        (Nat.mul_le_mul_right (BridgeTreeCredit.localPrice b) scale))
    apply RoundedRankedWarm.work G c (by omega) (by omega) S seed.vs.length _ leaves
      (warm hn hm G c normal seed leaves) b A K rank localScale four
    · intro H d base old small lower _ J z price data nd reach mass below dim
      have hit := below.trans (lower.trans rank)
      let send := fun s (smaller : s<score J z) q =>
        @bridgeNext _ ⟨n,m,hn,hm,G,c,normal⟩ _ _ short frame history (@next) s (smaller.trans_le (below.trans lower)) q
      by_cases empty : data.cut=[]
      · have cost := localCosts.empty hn hm S b top dim width hit price data nd reach empty send (by
          intro s smaller q a u ha hu T t norm one child eq fit pending
          obtain ⟨childShort,childFrame,seen,_,_,_,_,same⟩ := bridgeNext_spec
            (parent:=⟨n,m,hn,hm,G,c,normal⟩) short frame history (@next) s (smaller.trans_le (below.trans lower)) q
            ha hu T t norm one child eq fit pending
          rw [show send s smaller q ha hu T t norm one child eq fit pending = _ from same]
          have pay := ih ha hu T t norm child childShort childFrame seen s eq.le (by omega) fit
          exact pay.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (BridgeTreeCredit.localPrice s)
            (Nat.mul_le_mul_left A pending)) _))
        refine ⟨?_,?_⟩
        · intro _
          simpa only [leaves,dif_pos empty,empty,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false,send] using cost
        · simpa only [leaves,dif_pos empty,send] using
            (emptyRows (@centers) hn hm price data nd reach empty send).value.positive
      · have cost := localCosts.frozen hn hm S b top dim width hit price data nd reach empty
        have isFalse : data.cut.isEmpty=false := List.isEmpty_eq_false_iff.mpr empty
        refine ⟨?_,?_⟩
        · intro _
          simpa only [leaves,dif_neg empty,isFalse,Bool.not_false,if_true] using cost
        · simpa only [leaves,dif_neg empty] using
            (RoundedFrozenPhysical.read hn hm price data nd reach empty).value.positive

private theorem initial_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1) :
    (RoundedScalar.report hn hm c).ops+(2*G.nV+8)≤
      GeneratorUnitRate.unitRate (100000000128*2048+10) 6 (GeneratorUnitRate.dimension G) := by
  let S := 1+G.nV+G.nE
  let B := GeneratorUnitRate.dimension G
  have inside : S≤B := by dsimp [S,B,GeneratorUnitRate.dimension];omega
  have pos : 1≤B := by dsimp [B,GeneratorUnitRate.dimension];omega
  have v : G.nV≤B := by dsimp [B,GeneratorUnitRate.dimension];omega
  have bill := RoundedPositiveCalls.labels_cost (G:=G) hn hm c (fun j => (unit j).trans (by omega))
  change (RoundedScalar.report hn hm c).ops ≤ RoundedPositiveCalls.allowance n m S at bill
  have physical := RoundedPositiveCalls.allowance_physical G S le_rfl
  let shape := B^3*(B.sqrt+1)*(1+Nat.clog 2 B)^6
  have squares : S^2≤B^3 := (Nat.pow_le_pow_left inside 2).trans (Nat.pow_le_pow_right pos (by decide))
  have main : (RoundedScalar.report hn hm c).ops≤(100000000128*2048)*shape :=
    (bill.trans physical).trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ squares)
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt inside) 1))
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 inside) 1) 6)).trans_eq (by dsimp only [shape];ring))
  have linear : B≤shape := by
    have cube : B≤B^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
    exact cube.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))
  have beginFee : 2*G.nV+8≤10*shape := by omega
  exact (Nat.add_le_add main beginFee).trans_eq (by dsimp [shape,B,GeneratorUnitRate.unitRate];ring)

private theorem root_potential (K A B b q : ℕ) (size : b+1≤B) (queue : q≤B) :
    MixedTreeCredit.potential (K*(1+Nat.clog 2 B)^6) (A*(1+Nat.clog 2 B)^6) b q ≤
      GeneratorUnitRate.unitRate (K+A) 6 B := by
  let shape := B^3*(B.sqrt+1)
  let L := (1+Nat.clog 2 B)^6
  have root := Nat.add_le_add_right (Nat.sqrt_le_sqrt size) 1
  have core : BridgeTreeCredit.budget b≤shape := Nat.mul_le_mul (Nat.pow_le_pow_left size 3) root
  have store : q*BridgeTreeCredit.localPrice b≤shape := by
    have h := Nat.mul_le_mul queue (Nat.mul_le_mul (Nat.pow_le_pow_left size 2) root)
    exact h.trans_eq (by dsimp [shape]; ring)
  calc MixedTreeCredit.potential (K*L) (A*L) b q =
        (K*L)*BridgeTreeCredit.budget b+(A*L)*(q*BridgeTreeCredit.localPrice b) := by unfold MixedTreeCredit.potential;ring
       _ ≤ (K*L)*shape+(A*L)*shape := Nat.add_le_add (Nat.mul_le_mul_left _ core) (Nat.mul_le_mul_left _ store)
       _ = _ := by dsimp only [shape,L,GeneratorUnitRate.unitRate];ring

open private rows from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver
open private attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase

/-- Pay the opening rounded report and then every recursive call, using its
physical rank and its actual entering queue. -/
theorem solve_work (centers : MixedSharp.Classification) (K A : ℕ)
    (localCosts : ∀ B, LeafCosts (@centers) B (K*(1+Nat.clog 2 B)^6) (A*(1+Nat.clog 2 B)^6))
    (four : 4*A≤K) (scale : 32*RoundedRankedWarm.priceCoefficient≤A)
    (hn : 3≤n) (hm : 3≤m) :
    ClassifiedOriginal.UnitBound (solve (@centers) hn hm) (100000000128*2048+10+(K+A)) 6 := by
  intro G c normal
  have warm : WarmCosts := fun h₁ h₂ J d norm seed leaves =>
    RoundedRankedWarm.run_payment (by omega) (by omega) _ J d seed.vs (Archive.empty J d) norm
      seed.base seed.cost seed.cache (ForkTagPotential.unit_bound J d norm.1) leaves
  let b := G.nV+11*G.nE
  let B := GeneratorUnitRate.dimension G
  let L := (1+Nat.clog 2 B)^6
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let out := RoundedScalar.report pn pm c
  let seed : Seed pn pm G c := ⟨List.finRange G.nV,out.value.2,
    fun v gone => (gone (List.mem_finRange v)).elim,
    attained pn pm ((RoundedScalar.scalar_value pn pm c).symm : _ = out.value.2)⟩
  have fits : score G c<b+1 := by
    have sum : (∑j,c j)≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => normal.1 j)).trans_eq (by simp)
    have ord := ForkTagPotential.mass_le G c
    rw [ForkTagPotential.mass_eq] at ord
    dsimp only [score,b]
    omega
  let tree := drive (@centers) (b+1) hn hm G c normal seed fits (RecursivePriceScope.root_frame G c normal.1)
  have size : b+1≤B := by dsimp [B,b,GeneratorUnitRate.dimension]; omega
  have pending : seed.vs.length≤B := by
    change (List.finRange G.nV).length≤B
    rw [List.length_finRange];dsimp [B,GeneratorUnitRate.dimension];omega
  have fourL : 4*(A*L)≤K*L := (Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul_right L four)
  have scaleL : 32*(RoundedRankedWarm.priceCoefficient*L)≤A*L :=
    (Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul_right L scale)
  have paid : tree.ops≤MixedTreeCredit.potential (K*L) (A*L) b seed.vs.length :=
    drive_work ⟨n,m,hn,hm,G,c,normal⟩ (@centers) B (K*L) (A*L) (localCosts B) warm fourL scaleL
      (b+1) hn hm G c normal seed fits (RecursivePriceScope.root_frame G c normal.1) .root b
      (Nat.le_of_lt_succ fits) size (by dsimp only [b];omega)
  have treePay := paid.trans (root_potential K A B b seed.vs.length size pending)
  change out.ops+(2*G.nV+8)+tree.ops≤_
  exact (Nat.add_le_add (initial_work pn pm c normal.1) treePay).trans_eq (by unfold GeneratorUnitRate.unitRate;ring)

/-- The release padding wrapper pays the same logarithmic exponent at all
positive terminal arities, including groups of size one and two. -/
theorem positive_unit_work (centers : MixedSharp.Classification) (K A : ℕ)
    (localCosts : ∀ B, LeafCosts (@centers) B (K*(1+Nat.clog 2 B)^6) (A*(1+Nat.clog 2 B)^6))
    (four : 4*A≤K) (scale : 32*RoundedRankedWarm.priceCoefficient≤A)
    (hn : 0<n) (hm : 0<m) :
    ClassifiedOriginal.UnitBound (ClassifiedOriginal.PositiveArity.unit hn hm
      (fun ha hb => solve (@centers) ha hb))
      (ClassifiedOriginal.PositiveArity.coefficient (100000000128*2048+10+(K+A)) 6) 6 :=
  ClassifiedOriginal.PositiveArity.unit_work hn hm (fun ha hb => solve (@centers) ha hb)
    (fun ha hb => solve_work (@centers) K A localCosts four scale ha hb)
    (fun ha hb G c norm => solve_positive (@centers) ha hb G c norm)

end Multiflow.DoubleClique.Island.RoundedMixed
