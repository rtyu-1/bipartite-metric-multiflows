import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedMeasuredFrame

/-! The paid batch scan, archive update and disconnected bin solve use the
physical labels they computed. The bounds carry the rounded price charge
through every visited batch and through the unique split of a bin frame. -/

namespace Multiflow.DoubleClique.Island.RoundedPositiveCalls
open FrozenBatchSelector (TagAt Noncore)
open FrozenBatchPhase (Boundary setupBudget)
open PersistentForkLoop ForkTagPhases FrozenEdgeArchive FrozenColorCache OptimizedPricing
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ}
structure Read (hn : 2≤n) (hm : 2≤m) (o : Output n m) (a : Archive o.graph o.capacity) (S : ℕ) where
  next : Archive o.graph o.capacity
  tag : Option (TagAt hn hm o)
  reason : tag=none → Boundary o
  batches : ℕ
  ops : ℕ
  credits : batches+a.ids.card≤next.ids.card+1
  paid : ops≤batches*visitBudget n m S+setupBudget S

/-- The terminal owner table and archive membership are physical graph
operations. The quadratic overhead also covers building the finite
candidate set and merging the newly classified IDs. -/
def read (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀j,o.capacity j≤1) (eu : InnerEuler o.graph o.capacity)
    (a : Archive o.graph o.capacity) (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) : Read hn hm o a S := by
  let owners := SparseNewton.Prepared.ownerTable o.graph
  let es := (ordinaryList o.graph owners.value).toFinset
  let U := es.filter fun j => o.capacity j=1 ∧ j.val∉a.ids
  have eligible (j) : j∈U ↔ IsOrdinaryEdge o.graph j ∧ o.capacity j=1 ∧ j.val∉a.ids := by
    simp only [U,es,Finset.mem_filter,List.mem_toFinset]
    exact and_congr_left fun _ => ordinaryList_spec j
  let discovered := select hn hm o unit S room U (fun j h => ⟨((eligible j).mp h).1,((eligible j).mp h).2.1⟩)
  let safe j (h : j∈discovered.retired) := discovered.safe j h eu
  let next := a.add discovered.retired safe
  have count := a.add_card discovered.retired safe (fun j h => ((eligible j).mp (discovered.inSet h)).2.2)
  have charge := discovered.batch_le
  let setup := owners.ops+12*(o.graph.nE+1)^2
  refine ⟨next,discovered.tag,?_,discovered.batches,discovered.ops+setup,?_,?_⟩
  · intro stop
    match bad : discovered.noncore with
    | some w => exact .noncore w
    | none =>
      apply Boundary.frozen
      intro j ord live pos
      by_cases done : j.val∈a.ids
      · exact a.sound j done live
      · have one : o.capacity j=1 := (unit j).antisymm live
        exact safe j (discovered.complete stop bad j ((eligible j).mpr ⟨ord,one,done⟩) pos)
  · change discovered.batches+a.ids.card≤(a.add discovered.retired safe).ids.card+1
    omega
  · apply Nat.add_le_add discovered.paid
    have terms := SparseNewton.QueryBudget.terminal_count o.graph
    have E : o.graph.nE≤S := by omega
    have V : o.graph.nV≤S := by omega
    have bill := (SparseNewton.Prepared.owner_table_ops o.graph).trans (Nat.mul_le_mul V (terms.trans V))
    have sq := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (Nat.add_le_add_right E 1) 2)
    exact (Nat.add_le_add bill sq).trans_eq (Nat.add_comm ..)

end Multiflow.DoubleClique.Island.RoundedPositiveCalls

namespace Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded
open CutParity EdgePriceQuery OptimizedPricing ForkGridPhase GeneratorAssembly LiveCore BridgeMassOrder
open private one from Multiflow.Algorithm.TightEdges.DoubleCliqueScopedFrozenBins
open private splitWithin noDirect from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open private one_bill one_init recovered_positive gathered_positive index_ops connectivity_ops withScore from Multiflow.Complexity.Recursion.DoubleCliqueScopedBinEnvelope
open private gather totals Fold.rows Fold.setupOps Fold.childOps Fold.restoreOps weighted from Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork
open private Multiflow.DoubleClique.Island.RoundedPositiveCalls.allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
variable {n m k limit : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {V : Validity n m} [Hereditary V]
private theorem split_bill (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : ConnectedUnder n m k V)
    (P : Bool → ℕ → ℕ → Prop) {D : ℕ} (paid : PaidUnder finish P D) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c)
    (room : 1+G.nV+G.nE≤D) (short : old.cut.length≤G.nE) :
    let r := splitWithin hn hm finish base old off bound
    ∃ bs : List LeafBill,Distribution P (score G c) true bs ∧ CutCredit old.cut bs ∧ bs.length≤G.nV ∧ Positive r.value ∧
      r.ops≤RoundedPositiveCalls.allowance n m D+30*D^2+(48*D^2)*bs.length+11*k*G.nE+2*bs.length+(bs.map LeafBill.ops).sum := by
  let B := (OrdinaryBins.prepare G c).value
  let price := RoundedPositiveCalls.labels hn hm c
  let pin : price.value∈minimizers G c := RoundedPositiveCalls.labels_minimize hn hm c
  let a := one hn hm finish B price.value pin old off bound
  let T (q) := (prepare G (B.mask q)).value
  let cut (q) := (T q).projectCut (old.cut.filter fun e => B.owner e=q)
  let get (q) : LeafBill := ⟨!(cut q).isEmpty,score (T q).graph (T q).capacity,(a q).childOps⟩
  let bs := B.ids.map get
  have facts q := one_bill hn hm hk finish P paid B price.value pin old off bound q room
  have len : bs.length=B.ids.length := List.length_map _
  refine ⟨bs,⟨?_,?_,?_,by simp⟩,?_,len ▸ B.ids_le,gathered_positive B a (fun q => (facts q).2.1) B.ids,?_⟩
  · intro x mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact (facts q).1
  · simpa only [bs,List.map_map,Function.comp_def,get,T] using (MixedTreeCredit.compact_bin_scores B).le
  · intro _ x mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    change 0<score (T q).graph (T q).capacity
    rw [compact_score]
    exact MixedTreeCredit.bin_positive B q hq
  · intro unique
    have live (e) (mem : e∈old.cut) : 0<c e := ((old.correct.1 e).mp mem).2.1
    have share := (MixedTreeCredit.boundary_share B old.cut unique live).trans_eq (MixedTreeCredit.projected_scores B old.cut live).symm
    simpa only [bs,List.filter_map,List.map_map,Function.comp_def,get,cut,T] using share
  · have priceBound := (RoundedPositiveCalls.labels_cost hn hm c (fun e => (old.normal.1 e).trans (by omega))).trans (Multiflow.DoubleClique.Island.RoundedPositiveCalls.allowance_mono room)
    have init := index_ops G c D room
    have part (q : Fin G.nV) : (a q).setupOps≤48*D^2 :=
      (one_init hn hm finish B price.value pin old off bound q short).trans
        (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left room 2))
    have setup := weighted (α:=Fin G.nV) (fun q => (a q).setupOps) (fun _ => 0) 0 (48*D^2)
      (fun q => by simpa using part q) B.ids
    simp only [Nat.zero_mul,zero_add] at setup
    have restore := weighted (α:=Fin G.nV) (fun q => (a q).restoreOps) (fun q => (T q).graph.nE) (11*k) 2
      (fun q => by simpa only [Nat.mul_assoc] using (facts q).2.2) B.ids
    rw [show (B.ids.map (fun q => (T q).graph.nE)).sum=G.nE from component_edges B old.one] at restore
    change (OrdinaryBins.prepare G c).ops+price.ops+Fold.setupOps (gather B a B.ids)+
      Fold.childOps (gather B a B.ids)+Fold.restoreOps (gather B a B.ids)≤_
    obtain ⟨h₁,h₂,h₃⟩ := totals B a B.ids
    have charged : Fold.childOps (gather B a B.ids)=(bs.map LeafBill.ops).sum := by
      simpa only [bs,List.map_map,Function.comp_def,get] using h₂
    change price.ops≤RoundedPositiveCalls.allowance n m D at priceBound
    rw [len]
    omega

def price (n m : ℕ) (split : Bool) (D : ℕ) := if split then RoundedPositiveCalls.allowance n m D else 0

private theorem no_direct_bill (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : ConnectedUnder n m k V)
    (P : Bool → ℕ → ℕ → Prop) {D : ℕ} (paid : PaidUnder finish P D) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c)
    (room : 1+G.nV+G.nE≤D) (short : old.cut.length≤G.nE) :
    let r := noDirect hn hm finish base old off bound
    ∃ split bs,Distribution P (score G c) split bs ∧ CutCredit old.cut bs ∧ bs.length≤1+G.nV ∧ Positive r.value ∧
      r.ops≤price n m split D+50*D^2+48*D^2*bs.length+11*k*G.nE+2*bs.length+(bs.map LeafBill.ops).sum := by
  have check := connectivity_ops G D room
  unfold noDirect
  dsimp only
  split
  next hit =>
    let reach := (FrozenConnectivity.check_iff c (fun i => by rw [old.one]; decide)).mp
      ((FrozenConnectivity.measured_eq G).symm.trans hit)
    let a := finish G c base old off reach bound
    let b : LeafBill := ⟨!old.cut.isEmpty,score G c,a.ops⟩
    refine ⟨false,[b],⟨?_,by simp [b],by simp,by simp⟩,?_,by simp,(paid _ _ _ _ _ _ _ room).2,?_⟩
    · intro x mem
      rcases List.mem_singleton.mp mem with rfl
      exact (paid _ _ _ _ _ _ _ room).1
    · intro unique
      have sc : G.nE≤score G c := by simp [score,old.one]
      cases hc : old.cut with
      | nil => simp [hc]
      | cons j js => simpa [b,hc] using (show old.cut.length≤score G c from short.trans sc)
    · change (FrozenConnectivity.measured G).ops+a.ops≤_
      simp only [b,price,Bool.false_eq_true,if_false,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add] 
      omega
  next =>
    obtain ⟨bs,dist,credit,count,pos,work⟩ := split_bill hn hm hk finish P paid base old off bound room short
    refine ⟨true,bs,dist,credit,by omega,pos,?_⟩
    change (FrozenConnectivity.measured G).ops+_≤RoundedPositiveCalls.allowance n m D+50*D^2+48*D^2*bs.length+11*k*G.nE+2*bs.length+_
    omega

/-- In addition to one scalar query precisely on the disconnected branch,
this counts direct and component preparation, connectivity and every row
restoration. The accompanying output-length bound pays for a final filter. -/
def localFrame (n m : ℕ) (split : Bool) (k D E cutLength parts : ℕ) :=
  price n m split D+82*D^2+48*D^2*parts+22*k*E+2*parts+2*cutLength+2

private theorem final_bill (hn : 0<n) (hm : 0<m) (hk : 0<k)
    (finish : ConnectedUnder n m k V)
    (P : Bool → ℕ → ℕ → Prop) {D : ℕ} (paid : PaidUnder finish P D) (base : ℕ) (old : FrozenInput G c base)
    (a : DirectPeel.Data G c k) (T : View G a.capacity) (compact : FrozenInput T.graph T.capacity (base-2*a.gain))
    (projected : compact.cut=T.projectCut old.cut) (short : compact.cut.length≤T.graph.nE) (off : NoSleeves.NoDirect T.capacity)
    (bound : V T.graph T.capacity)
    (room : 1+G.nV+G.nE≤D) :
    let r := noDirect hn hm finish (base-2*a.gain) compact off bound
    ∃ split bs,Distribution P (score G c) split bs ∧ CutCredit old.cut bs ∧ bs.length≤1+G.nV ∧
      (a.recover hn hm hk (T.recover hn hm r.value)).val.length≤(11*k+1)*G.nE+2 ∧
      DirectWork.setupBudget G old.cut.length+r.ops+DirectWork.restoreCharge r.value.val ≤
        localFrame n m split k D G.nE old.cut.length bs.length+(bs.map LeafBill.ops).sum := by
  have v : T.graph.nV≤G.nV := by simpa using Fintype.card_le_of_injective _ T.vertex.injective
  have e : T.graph.nE≤G.nE := by simpa using Fintype.card_le_of_injective _ T.edge.injective
  let r := noDirect hn hm finish (base-2*a.gain) compact off bound
  obtain ⟨split,bs,dist,credit,count,pos,work⟩ := no_direct_bill hn hm hk finish P paid _ compact off bound (by omega) short
  have ds := direct_score a
  have scoreLe : score T.graph T.capacity≤score G c := (compact_score _ T).le.trans (by omega)
  have restored := DirectWork.restoreCharge_le hk r.value.val pos compact.normal.1 r.value.property.1
  have upper := (DirectWork.setupBudget_quadratic G old.cut.length).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega : G.nV+G.nE+1≤D) 2)) _)
  have kE := Nat.mul_le_mul_left (11*k) e
  have fee : DirectWork.restoreCharge r.value.val≤11*k*G.nE+2 :=
    restored.trans (by simpa only [Nat.mul_assoc] using Nat.add_le_add_right kE 2)
  refine ⟨split,bs,⟨dist.checked,dist.totalScore.trans scoreLe,dist.positive,dist.one⟩,?_,by omega,?_,?_⟩
  · intro unique
    have live (j) (hit : j∈old.cut) : 0<a.capacity j := (((a.frozen hn hm hk old.correct).1 j).mp hit).2.1
    have exactSize := T.projectCut_exact old.cut unique live
    have bound := credit (projected ▸ T.projectCut_nodup old.cut)
    rw [projected,exactSize] at bound
    exact bound
  · change ((r.value.val.map _ )++a.rows).length≤_
    rw [List.length_append,List.length_map]
    have rows : r.value.val.length≤DirectWork.restoreCharge r.value.val := by unfold DirectWork.restoreCharge;omega
    have arows := a.length
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · change r.ops≤_ at work
    change DirectWork.setupBudget G old.cut.length+r.ops+DirectWork.restoreCharge r.value.val≤_
    unfold localFrame
    have twice : 22*k*G.nE=11*k*G.nE+11*k*G.nE := by ring
    omega

/-- The selected physical connected callback fees are kept individually.
The bridge score of the family is bounded by the input score; every
component of a split has positive score. -/
theorem run_under_envelope (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedUnder n m k V) (valid : V G c)
    (P : Bool → ℕ → ℕ → Prop) (D : ℕ) (paid : PaidUnder finish P D) (room : 1+G.nV+G.nE≤D) :
    let r := runUnder hn hm hk G c base old finish valid
    ∃ split bs,Distribution P (score G c) split bs ∧ CutCredit old.cut bs ∧ bs.length≤1+G.nV ∧
      r.value.val.length≤(11*k+1)*G.nE+2 ∧
      r.ops≤localFrame n m split k D G.nE old.cut.length bs.length+(bs.map LeafBill.ops).sum := by
  let a := (DirectPeel.prepare G c k).value
  let T := (prepare G a.capacity).value
  have setup : (DirectPeel.prepare G c k).ops+(prepare G a.capacity).ops+DirectWork.cutCharge T old.cut≤
      DirectWork.setupBudget G old.cut.length :=
    Nat.add_le_add (Nat.add_le_add (DirectPeel.prepare_ops G c k) (prepare_ops G _)) (DirectWork.cutCharge_le T old.cut)
  let child := T.transport hn hm (a.unit old.normal.1) (fun v ord =>
    Or.inr ((a.degrees v ord).trans (old.normal.2 v ord)))
    (fun p mp v ord _ => old.core p (a.minimizers_eq ▸ mp) v ord)
    (a.cost hn hm hk old.attained) old.cut (a.frozen hn hm hk old.correct)
      (fun v j p => old.loopless v j (p.trans_le (a.le j)))
      (FrozenForkClosure.direct hn hm a old.attained (old.closed hn hm))
  have bound : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce a.le valid)
  have h := final_bill hn hm hk finish P paid base old a T child rfl (T.projectCut_length old.cut)
    (T.retainedNoDirect a.noDirect) bound room
  obtain ⟨split,bs,dist,credit,count,rows,ops⟩ := h
  exact ⟨split,bs,dist,credit,count,rows,(Nat.add_le_add_right (Nat.add_le_add_right setup _) _).trans ops⟩

def runWithinScore (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedWithinScore n m k (ForkTagPotential.mass G c) (score G c)) :
    AlgorithmArithmeticSparse.Work (Answer G c k) :=
  runUnder hn hm hk G c base old (withScore finish) ⟨le_rfl,le_rfl⟩

theorem run_score_envelope (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedWithinScore n m k (ForkTagPotential.mass G c) (score G c))
    (P : Bool → ℕ → ℕ → Prop) (D : ℕ) (paid : PaidScore finish P D) (room : 1+G.nV+G.nE≤D) :
    let r := runWithinScore hn hm hk G c base old finish
    ∃ split bs,Distribution P (score G c) split bs ∧ CutCredit old.cut bs ∧ bs.length≤1+G.nV ∧
      r.value.val.length≤(11*k+1)*G.nE+2 ∧
      r.ops≤localFrame n m split k D G.nE old.cut.length bs.length+(bs.map LeafBill.ops).sum :=
  run_under_envelope hn hm hk G c base old (withScore finish) ⟨le_rfl,le_rfl⟩ P D
    (fun H d b x nd conn bounds fits => paid H d b x nd conn bounds.1 bounds.2 fits) room

end Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded

namespace Multiflow.DoubleClique.Island.MixedMeasuredFrame.Rounded
open GeneratorAssembly AlgorithmArithmeticSparse BridgeMassOrder BridgeTreeCredit
open PersistentForkLoop FrozenEdgeArchive ForkGridPhase LiveCore ScopedFrozenBins
variable {n m : ℕ}
def finish (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (leaves : Leaves n m (ForkTagPotential.mass G c) (score G c)) :
    RankedWarm.Finish n m 2 (ForkTagPotential.mass G c) (score G c) ℕ := fun H d base old bound edgeBound =>
  let r := ScopedFrozenBins.Rounded.runWithinScore hn hm (by decide : 0<2) H d base old (leaves H d base old bound edgeBound)
  let a := r.value
  (⟨RawPaths.positiveCounts a.val,RawPaths.positiveCounts_optimal a.property,
    fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2⟩,r.ops+a.val.length)

end Multiflow.DoubleClique.Island.MixedMeasuredFrame.Rounded
