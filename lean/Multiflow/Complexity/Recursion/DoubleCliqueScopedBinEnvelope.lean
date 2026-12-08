import Multiflow.Algorithm.TightEdges.DoubleCliqueScopedFrozenBins
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedBoundaryIds

/-! Arithmetic and disjoint connected calls made by the mass-scoped direct
peel and ordinary-component dispatcher. -/
namespace Multiflow.DoubleClique.Island.ScopedFrozenBins
open CutParity EdgePriceQuery OptimizedPricing ForkGridPhase GeneratorAssembly LiveCore
open BridgeMassOrder
open private one splitWithin noDirect from Multiflow.Algorithm.TightEdges.DoubleCliqueScopedFrozenBins
open private labelsReport labels_cost from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private gather totals Fold.rows Fold.setupOps Fold.childOps Fold.restoreOps weighted from Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork
variable {n m k limit : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

/-- A direct peel preserves the ordinary contribution and removes exactly
the total capacity of its discarded direct edges from the bridge score. -/
theorem direct_score (a : DirectPeel.Data G c k) :
    score G a.capacity + ((∑e,c e)-(∑e,a.capacity e)) = score G c := by
  have ord : ordinaryMass G a.capacity=ordinaryMass G c := by
    unfold ordinaryMass
    apply Finset.sum_congr rfl
    intro j _
    split
    next h => exact a.ordinary j h
    next => rfl
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => a.le j)
  unfold score
  omega

structure LeafBill where
  frozen : Bool
  score : ℕ
  ops : ℕ

abbrev Positive (a : Answer G c k) := ∀ z∈a.val,0<z.2

variable {V : Validity n m} [Hereditary V]

abbrev PaidUnder (finish : ConnectedUnder n m k V) (P : Bool → ℕ → ℕ → Prop) (D : ℕ) :=
  ∀ H d b x nd conn bound,1+H.nV+H.nE≤D →
    let a:=finish H d b x nd conn bound
    P (!x.cut.isEmpty) (score H d) a.ops ∧ Positive a.value

abbrev Paid (finish : ConnectedWithin n m k limit) (P : Bool → ℕ → ℕ → Prop) (D : ℕ) := PaidUnder finish P D

private theorem recovered_positive (T : View G c) (hn : 0<n) (hm : 0<m)
    (a : Answer T.graph T.capacity k) (h : Positive a) : Positive (T.recover hn hm a) := by
  intro z mem
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
  exact eq ▸ h y hy

private theorem one_bill (hn : 0<n) (hm : 0<m) (hk : 0<k)
    (finish : ConnectedUnder n m k V) (P : Bool → ℕ → ℕ → Prop) {D : ℕ} (paid : PaidUnder finish P D)
    (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c) {base : ℕ}
    (old : FrozenInput G c base) (off : NoSleeves.NoDirect c) (bound : V G c)
    (q : Fin G.nV) (room : 1+G.nV+G.nE≤D) :
    let T := (prepare G (B.mask q)).value
    let a := one hn hm finish B f pin old off bound q
    P (!(T.projectCut (old.cut.filter fun e => B.owner e=q)).isEmpty) (score T.graph T.capacity) a.childOps ∧
    Positive a.answer ∧ a.restoreOps≤11*(k*T.graph.nE)+2 := by
  let d := B.mask q
  let setup := prepare G d
  let T := setup.value
  let shape := B.normal old.normal.1 old.normal.2 q
  let score := bill d f
  let cut := old.cut.filter (fun e => B.owner e=q)
  let compact := T.transport hn hm shape.1 shape.2
    (fun g min v ord live => B.mask_core q f pin old.core g min v ord (B.group_of_degree q v ord live))
    (base:=score) (B.cached_value q hn hm f pin) cut (B.mask_frozen q hn hm f pin old.cut old.correct)
    (fun v j p => old.loopless v j (p.trans_le (show B.mask q j≤c j by unfold OrdinaryBins.Bins.mask; split <;> omega)))
    (FrozenForkClosure.component hn hm B f pin old.attained (old.closed hn hm) q)
  have lives (v : Fin T.graph.nV) (ord : Ordinary T.graph v) : B.group (T.vertex v)=q := by
    apply B.group_of_degree q _ ((T.ordinary v).mp ord)
    rw [←T.degree_eq,compact.normal.2 v ord]
    decide
  have nodirect : NoSleeves.NoDirect d := by
    intro e s t adj
    simp [d,OrdinaryBins.Bins.mask,off e s t adj]
  have childBound : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce (by
    intro e
    change B.mask q e≤c e
    unfold OrdinaryBins.Bins.mask
    split <;> omega) bound)
  let solved := finish T.graph T.capacity score compact (T.retainedNoDirect nodirect)
    (fun u v ou ov => T.liftReach u v (B.path q _ _ (lives u ou) (lives v ov))) childBound
  have v : T.graph.nV≤G.nV := by simpa using Fintype.card_le_of_injective _ T.vertex.injective
  have e : T.graph.nE≤G.nE := by simpa using Fintype.card_le_of_injective _ T.edge.injective
  have small : 1+T.graph.nV+T.graph.nE≤D := by omega
  have accepts := paid T.graph T.capacity score compact (T.retainedNoDirect nodirect)
    (fun u v ou ov => T.liftReach u v (B.path q _ _ (lives u ou) (lives v ov))) childBound small
  exact ⟨accepts.1,recovered_positive T hn hm solved.value accepts.2,
    DirectWork.restoreCharge_le hk _ accepts.2 compact.normal.1 solved.value.property.1⟩

private theorem one_init (hn : 0<n) (hm : 0<m) (finish : ConnectedUnder n m k V)
    (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c) {base : ℕ}
    (old : FrozenInput G c base) (off : NoSleeves.NoDirect c) (bound : V G c)
    (q : Fin G.nV) (short : old.cut.length≤G.nE) :
    (one hn hm finish B f pin old off bound q).setupOps≤48*(1+G.nV+G.nE)^2 := by
  let T := (prepare G (B.mask q)).value
  let cut := old.cut.filter (fun e => B.owner e=q)
  change (prepare G (B.mask q)).ops+DirectWork.cutCharge T cut+4*G.nE+3*old.cut.length+8≤_
  have init := Nat.add_le_add (prepare_ops G (B.mask q)) (DirectWork.cutCharge_le T cut)
  have len : cut.length≤old.cut.length := List.length_filter_le _ _
  have grid := DirectWork.setupBudget_quadratic G old.cut.length
  unfold DirectWork.setupBudget at grid
  let S := 1+G.nV+G.nE
  have linear : S≤S^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by dsimp [S];omega)
  change _≤48*S^2
  rw [show G.nV+G.nE+1=S by unfold S;omega] at grid
  have low : 1+G.nE≤S := by unfold S;omega
  omega

private theorem gathered_positive (B : OrdinaryBins.Bins G c) (a : ∀ q,DirectWork.Report G (B.mask q) k)
    (pos : ∀q,Positive (a q).answer) (qs : List (Fin G.nV)) :
    ∀ z∈Fold.rows (gather B a qs),0<z.2 := by
  induction qs with
  | nil => simp [gather]
  | cons q qs ih =>
    intro z mem
    rcases List.mem_append.mp mem with h|h
    · exact pos q z h
    · exact ih z h

/-- The list describes exactly the connected calls charged in the returned
operation count. Only a split invokes the scalar pricing subroutine. -/
structure Distribution (P : Bool → ℕ → ℕ → Prop) (parent : ℕ) (split : Bool) (bs : List LeafBill) : Prop where
  checked : ∀ x∈bs,P x.frozen x.score x.ops
  totalScore : (bs.map LeafBill.score).sum≤parent
  positive : split=true → ∀x∈bs,0<x.score
  one : split=false → bs.length=1

def CutCredit {α : Type} (cut : List α) (bs : List LeafBill) : Prop :=
  cut.Nodup → cut.length≤((bs.filter LeafBill.frozen).map LeafBill.score).sum

private theorem index_ops (G : Network n m) (c : Fin G.nE→ℕ) (D : ℕ)
    (room : 1+G.nV+G.nE≤D) : (OrdinaryBins.prepare G c).ops≤30*D^2 := by
  have init := OrdinaryBins.prepare_ops G c
  have ts : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have v : G.nV≤D := by omega
  have e : G.nE+1≤D := by omega
  have one : D≤D^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : G.nV*(n+m)≤D^2 := by rw [pow_two];exact Nat.mul_le_mul v (ts.trans v)
  have h₂ : (G.nE+1)*G.nV≤D^2 := by rw [pow_two];exact Nat.mul_le_mul e v
  have h₃ : (G.nE+1)^2≤D^2 := Nat.pow_le_pow_left e 2
  omega

open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork in
private theorem split_bill (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : ConnectedUnder n m k V)
    (P : Bool → ℕ → ℕ → Prop) {D : ℕ} (paid : PaidUnder finish P D) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c)
    (room : 1+G.nV+G.nE≤D) (short : old.cut.length≤G.nE) :
    let r := splitWithin hn hm finish base old off bound
    ∃ bs : List LeafBill,Distribution P (score G c) true bs ∧ CutCredit old.cut bs ∧ bs.length≤G.nV ∧ Positive r.value ∧
      r.ops≤PositiveSweepWork.allowance D+30*D^2+(48*D^2)*bs.length+11*k*G.nE+2*bs.length+(bs.map LeafBill.ops).sum := by
  let B := (OrdinaryBins.prepare G c).value
  let price := labelsReport hn hm c
  let pin : price.value∈minimizers G c := BoundedQuery.labels_minimize hn hm c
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
  · have priceBound := (labels_cost hn hm c (fun e => (old.normal.1 e).trans (by omega))).trans (allowance_mono room)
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
    change price.ops≤PositiveSweepWork.allowance D at priceBound
    rw [len]
    omega

private theorem connectivity_ops (G : Network n m) (D : ℕ) (room : 1+G.nV+G.nE≤D) :
    (FrozenConnectivity.measured G).ops≤20*D^2 := by
  have h := FrozenConnectivity.measured_bound G
  have term : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have v : G.nV≤D := by omega
  have d : D≤D^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : G.nV*(n+m)≤D^2 := by rw [pow_two];exact Nat.mul_le_mul v (term.trans v)
  have h₂ : (G.nE+1)*G.nV≤D^2 := by rw [pow_two];exact Nat.mul_le_mul (by omega) v
  omega

def price (split : Bool) (D : ℕ) := if split then PositiveSweepWork.allowance D else 0

private theorem no_direct_bill (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : ConnectedUnder n m k V)
    (P : Bool → ℕ → ℕ → Prop) {D : ℕ} (paid : PaidUnder finish P D) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c)
    (room : 1+G.nV+G.nE≤D) (short : old.cut.length≤G.nE) :
    let r := noDirect hn hm finish base old off bound
    ∃ split bs,Distribution P (score G c) split bs ∧ CutCredit old.cut bs ∧ bs.length≤1+G.nV ∧ Positive r.value ∧
      r.ops≤price split D+50*D^2+48*D^2*bs.length+11*k*G.nE+2*bs.length+(bs.map LeafBill.ops).sum := by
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
    change (FrozenConnectivity.measured G).ops+_≤PositiveSweepWork.allowance D+50*D^2+48*D^2*bs.length+11*k*G.nE+2*bs.length+_
    omega

/-- In addition to one scalar query precisely on the disconnected branch,
this counts direct and component preparation, connectivity and every row
restoration. The accompanying output-length bound pays for a final filter. -/
def localFrame (split : Bool) (k D E cutLength parts : ℕ) :=
  price split D+82*D^2+48*D^2*parts+22*k*E+2*parts+2*cutLength+2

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
        localFrame split k D G.nE old.cut.length bs.length+(bs.map LeafBill.ops).sum := by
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
      r.ops≤localFrame split k D G.nE old.cut.length bs.length+(bs.map LeafBill.ops).sum := by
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

theorem run_envelope (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedWithin n m k (ForkTagPotential.mass G c))
    (P : Bool → ℕ → ℕ → Prop) (D : ℕ) (paid : Paid finish P D) (room : 1+G.nV+G.nE≤D) :
    let r := runWithinMass hn hm hk G c base old finish
    ∃ split bs,Distribution P (score G c) split bs ∧ CutCredit old.cut bs ∧ bs.length≤1+G.nV ∧
      r.value.val.length≤(11*k+1)*G.nE+2 ∧
      r.ops≤localFrame split k D G.nE old.cut.length bs.length+(bs.map LeafBill.ops).sum :=
  run_under_envelope hn hm hk G c base old finish (Nat.le_refl _) P D paid room

abbrev ScoreBound (n m M S : ℕ) : Validity n m := fun H d => ForkTagPotential.mass H d≤M ∧ score H d≤S

instance scoreHereditary (M S : ℕ) : Hereditary (ScoreBound n m M S) where
  reduce := by
    intro G d e le old
    have om := mass_mono (G:=G) d e le
    have od : ordinaryMass G d≤ordinaryMass G e := by
      simpa only [ForkTagPotential.mass_eq] using om
    have sumCap := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => le j)
    exact ⟨om.trans old.1,(Nat.add_le_add (Nat.mul_le_mul_left 2 od) sumCap).trans old.2⟩
  restrict := by
    intro G c T old
    change ForkTagPotential.mass T.graph T.capacity≤M ∧ score T.graph T.capacity≤S
    rw [CleanupMass.compact_mass,compact_score]
    exact old

abbrev ConnectedWithinScore (n m k M S : ℕ) := (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) →
  FrozenInput H d base → NoSleeves.NoDirect d →
  (∀ u v,Ordinary H u → Ordinary H v → Relation.ReflTransGen (OrdinaryLink H d) u v) →
  ForkTagPotential.mass H d≤M → score H d≤S → AlgorithmArithmeticSparse.Work (Answer H d k)

private abbrev withScore {M S : ℕ} (f : ConnectedWithinScore n m k M S) :
    ConnectedUnder n m k (ScoreBound n m M S) :=
  fun H d base old nd conn bounds => f H d base old nd conn bounds.1 bounds.2

/-- Both inequalities passed to recursion are erased. The direct and bin
dispatcher is the one used by the mass-only API. -/
def runWithinScore (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedWithinScore n m k (ForkTagPotential.mass G c) (score G c)) :
    AlgorithmArithmeticSparse.Work (Answer G c k) :=
  runUnder hn hm hk G c base old (withScore finish) ⟨le_rfl,le_rfl⟩

abbrev PaidScore {M S : ℕ} (finish : ConnectedWithinScore n m k M S) (P : Bool → ℕ → ℕ → Prop) (D : ℕ) :=
  ∀ H d b x nd conn mass small,1+H.nV+H.nE≤D →
    let a:=finish H d b x nd conn mass small
    P (!x.cut.isEmpty) (score H d) a.ops ∧ Positive a.value

theorem run_score_envelope (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedWithinScore n m k (ForkTagPotential.mass G c) (score G c))
    (P : Bool → ℕ → ℕ → Prop) (D : ℕ) (paid : PaidScore finish P D) (room : 1+G.nV+G.nE≤D) :
    let r := runWithinScore hn hm hk G c base old finish
    ∃ split bs,Distribution P (score G c) split bs ∧ CutCredit old.cut bs ∧ bs.length≤1+G.nV ∧
      r.value.val.length≤(11*k+1)*G.nE+2 ∧
      r.ops≤localFrame split k D G.nE old.cut.length bs.length+(bs.map LeafBill.ops).sum :=
  run_under_envelope hn hm hk G c base old (withScore finish) ⟨le_rfl,le_rfl⟩ P D
    (fun H d b x nd conn bounds fits => paid H d b x nd conn bounds.1 bounds.2 fits) room

end Multiflow.DoubleClique.Island.ScopedFrozenBins
