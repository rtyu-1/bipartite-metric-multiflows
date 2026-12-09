import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinSolve
import Multiflow.Algorithm.UnitReduction.DoubleCliqueDirectPeelWork

/-! Physical accounting for ordinary-component decomposition. The pricing pin
is obtained once. The counters travel alongside the child answers used in
the joined stock, and the route-restore bound sums over disjoint live slots. -/
namespace Multiflow.DoubleClique.Island.LiveCore.BinWork
open CutParity EdgePriceQuery OptimizedPricing ForkGridPhase GeneratorAssembly AlgorithmArithmeticSparse
open private labelsReport labels_cost from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private collect from Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinAssembly
open private part from Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinSolve
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

abbrev MeteredFinish (n m k : ℕ) := (G : Network n m) → (c : Fin G.nE→ℕ) → (base : ℕ) →
  FrozenInput G c base → NoSleeves.NoDirect c →
  (∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v) → Work (Answer G c k)

private def answerOnly (finish : MeteredFinish n m k) : ConnectedFinish n m k :=
  fun H d base x nd reach => (finish H d base x nd reach).value

private def one (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k)
    (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c) {base : ℕ} (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (q : Fin G.nV) : DirectWork.Report G (B.mask q) k := by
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
  let solved := finish T.graph T.capacity score compact (T.retainedNoDirect nodirect)
    fun u v ou ov => T.liftReach u v (B.path q _ _ (lives u ou) (lives v ov))
  exact ⟨T.recover hn hm solved.value,setup.ops+DirectWork.cutCharge T cut+4*G.nE+3*old.cut.length+8,
    solved.ops,DirectWork.restoreCharge solved.value.val⟩

private theorem same_one (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k)
    (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c) {base : ℕ} (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (q : Fin G.nV) :
    (one hn hm finish B f pin old off q).answer=part hn hm (answerOnly finish) B f pin old off q := rfl

private structure Fold (G : Network n m) where
  rows : Counts G
  setupOps : ℕ
  childOps : ℕ
  restoreOps : ℕ

private def gather (B : OrdinaryBins.Bins G c) (a : ∀ q,DirectWork.Report G (B.mask q) k) :
    List (Fin G.nV) → Fold G
  | [] => ⟨[],0,0,0⟩
  | q::qs =>
    let s := a q
    let tail := gather B a qs
    ⟨s.answer.val++tail.rows,s.setupOps+tail.setupOps,s.childOps+tail.childOps,s.restoreOps+tail.restoreOps⟩

private theorem totals (B : OrdinaryBins.Bins G c) (a : ∀ q,DirectWork.Report G (B.mask q) k)
    (qs : List (Fin G.nV)) :
    (gather B a qs).setupOps=(qs.map (fun q => (a q).setupOps)).sum ∧
    (gather B a qs).childOps=(qs.map (fun q => (a q).childOps)).sum ∧
    (gather B a qs).restoreOps=(qs.map (fun q => (a q).restoreOps)).sum := by
  induction qs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons q qs ih => simp only [gather,List.map_cons,List.sum_cons,ih.1,ih.2.1,ih.2.2,true_and]

private theorem rows_eq (hn : 0<n) (hm : 0<m) (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c)
    (a : ∀ q,DirectWork.Report G (B.mask q) k) (qs : List (Fin G.nV)) :
    (gather B a qs).rows=(collect B hn hm f pin (fun q => (a q).answer) qs).val := by
  induction qs with
  | nil => rfl
  | cons q qs rest => exact congrArg ((a q).answer.val++·) rest

structure Report (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) extends DirectWork.Report G c k where
  pricingOps : ℕ

/-- The metered run holds the pricing witness, bin table and child reports
in shared local variables. The parent stock uses these very child outputs. -/
def run (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) : Report G c k := by
  let bins := OrdinaryBins.prepare G c
  let B := bins.value
  let price := labelsReport hn hm c
  let pin : price.value∈minimizers G c := BoundedQuery.labels_minimize hn hm c
  let a := one hn hm finish B price.value pin old off
  let solved := gather B a B.ids
  let good := (B.assemble hn hm price.value pin (fun q => (a q).answer)).property
  exact ⟨⟨⟨solved.rows,(rows_eq hn hm B price.value pin a B.ids) ▸ good⟩,
    bins.ops+solved.setupOps,solved.childOps,solved.restoreOps⟩,price.ops⟩

theorem same_answer (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) :
    (run hn hm finish base old off).answer=withConnected hn hm (answerOnly finish) G c base old off := by
  let B := (OrdinaryBins.prepare G c).value
  let f := (labelsReport hn hm c).value
  let pin : f∈minimizers G c := BoundedQuery.labels_minimize hn hm c
  exact Subtype.ext (rows_eq hn hm B f pin (one hn hm finish B f pin old off) B.ids)

theorem pricing_bound (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) : (run hn hm finish base old off).pricingOps≤PositiveSweepWork.allowance (1+G.nV+G.nE) :=
  labels_cost hn hm c (fun e => (old.normal.1 e).trans (by omega))

private theorem weighted {α : Type} (f g : α→ℕ) (a b : ℕ) (localBound : ∀q,f q≤a*g q+b) (qs : List α) :
    (qs.map f).sum≤a*(qs.map g).sum+b*qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    have two := Nat.add_le_add (localBound q) ih
    omega

private def perSetup (G : Network n m) (L : ℕ) := DirectWork.setupBudget G L+4*G.nE+3*L+8

private theorem one_setup (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k)
    (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c) {base : ℕ}
    (old : FrozenInput G c base) (off : NoSleeves.NoDirect c) (q : Fin G.nV) :
    (one hn hm finish B f pin old off q).setupOps≤perSetup G old.cut.length := by
  let d := B.mask q
  let T := (prepare G d).value
  let cut := old.cut.filter (fun e => B.owner e=q)
  have len : cut.length≤old.cut.length := List.length_filter_le _ _
  change (prepare G d).ops+DirectWork.cutCharge T cut+4*G.nE+3*old.cut.length+8≤_
  have bound := Nat.add_le_add (prepare_ops G d) (DirectWork.cutCharge_le T cut)
  unfold perSetup DirectWork.setupBudget
  omega

/-- Canonical cuts constructed by compact projection have at most one entry
per edge. A duplicate-containing input may instead be bounded directly via
the `perSetup` summand. -/
theorem setup_bound (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (short : old.cut.length≤G.nE) :
    (run hn hm finish base old off).setupOps≤80*(G.nV+G.nE+1)^3 := by
  let bins := OrdinaryBins.prepare G c
  let B := bins.value
  let price := labelsReport hn hm c
  let pin : price.value∈minimizers G c := BoundedQuery.labels_minimize hn hm c
  let a := one hn hm finish B price.value pin old off
  let S := G.nV+G.nE+1
  have per : perSetup G old.cut.length≤48*S^2 := by
    have p := DirectWork.setupBudget_quadratic G old.cut.length
    have e : G.nE≤S := by unfold S;omega
    have one : 1≤S := by unfold S;omega
    have square : S≤S^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right S one
    change DirectWork.setupBudget G old.cut.length+4*G.nE+3*old.cut.length+8≤48*S^2
    change DirectWork.setupBudget G old.cut.length≤32*S^2+2*old.cut.length at p
    omega
  have child := weighted (fun q => (a q).setupOps) (fun _ => 0) 0 (48*S^2)
    (fun q => by simpa using (one_setup hn hm finish B price.value pin old off q).trans per) B.ids
  simp only [Nat.zero_mul,zero_add] at child
  have all := child.trans (Nat.mul_le_mul_left _ B.ids_le)
  have first := OrdinaryBins.prepare_ops G c
  have ts : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have index : bins.ops≤30*S^2 := by
    have v : G.nV≤S := by unfold S;omega
    have e : G.nE+1≤S := by unfold S;omega
    have one : 1≤S := by unfold S;omega
    have sq : S≤S^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right S one
    have h1 : G.nV*(n+m)≤S^2 := by rw [pow_two];exact Nat.mul_le_mul v (ts.trans v)
    have h2 : (G.nE+1)*G.nV≤S^2 := by rw [pow_two];exact Nat.mul_le_mul e v
    have h3 : (G.nE+1)^2≤S^2 := Nat.pow_le_pow_left e 2
    change bins.ops≤G.nV*(n+m)+(G.nE+1)*G.nV+8*(G.nE+1)^2+4*G.nV at first
    omega
  change bins.ops+(gather B a B.ids).setupOps≤_
  rw [(totals _ _ _).1]
  have whole := Nat.add_le_add index all
  apply whole.trans
  change 30*S^2+48*S^2*G.nV≤80*S^3
  have v : G.nV≤S := by unfold S;omega
  have pos : 0<S := by unfold S;omega
  have power : S^2≤S^3 := by rw [pow_succ];exact Nat.le_mul_of_pos_right _ pos
  have prod := Nat.mul_le_mul_left (48*S^2) v
  rw [show 48*S^2*S=48*S^3 by ring] at prod
  omega

/-- If the physical connected solver charges at most `rate*edges+extra`
on its input, child work composes against the sum of disjoint live slots. -/
theorem child_bound (hn : 0<n) (hm : 0<m) (finish : MeteredFinish n m k) (rate extra : ℕ)
    (localBound : ∀ H d q x nd reach,(finish H d q x nd reach).ops≤rate*H.nE+extra)
    (base : ℕ) (old : FrozenInput G c base) (off : NoSleeves.NoDirect c) :
    (run hn hm finish base old off).childOps≤rate*G.nE+extra*G.nV := by
  let B := (OrdinaryBins.prepare G c).value
  let price := labelsReport hn hm c
  let pin : price.value∈minimizers G c := BoundedQuery.labels_minimize hn hm c
  let a := one hn hm finish B price.value pin old off
  let size (q) := (prepare G (B.mask q)).value.graph.nE
  have each (q) : (a q).childOps≤rate*size q+extra := localBound _ _ _ _ _ _
  change (gather B a B.ids).childOps≤_
  rw [(totals _ _ _).2.1]
  have joined := weighted _ size rate extra each B.ids
  rw [show (B.ids.map size).sum=G.nE from component_edges B old.one] at joined
  exact joined.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ B.ids_le) _)

theorem restore_bound (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : MeteredFinish n m k)
    (positive : ∀ H d q x nd reach,∀ z∈(finish H d q x nd reach).value.val,0<z.2)
    (base : ℕ) (old : FrozenInput G c base) (off : NoSleeves.NoDirect c) :
    (run hn hm finish base old off).restoreOps≤11*k*G.nE+2*G.nV := by
  let B := (OrdinaryBins.prepare G c).value
  let price := labelsReport hn hm c
  let pin : price.value∈minimizers G c := BoundedQuery.labels_minimize hn hm c
  let a := one hn hm finish B price.value pin old off
  let size (q) := (prepare G (B.mask q)).value.graph.nE
  have read (H : Network n m) (d) (s) (x : FrozenInput H d s) (nd) (reach) :
      DirectWork.restoreCharge (finish H d s x nd reach).value.val≤(11*k)*H.nE+2 := by
    simpa [Nat.mul_assoc] using DirectWork.restoreCharge_le hk _ (positive H d s x nd reach)
      x.normal.1 (finish H d s x nd reach).value.property.1
  have each (q) : (a q).restoreOps≤(11*k)*size q+2 := read _ _ _ _ _ _
  change (gather B a B.ids).restoreOps≤_
  rw [(totals _ _ _).2.2]
  have joined := weighted _ size (11*k) 2 each B.ids
  rw [show (B.ids.map size).sum=G.nE from component_edges B old.one] at joined
  exact joined.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ B.ids_le) _)

end Multiflow.DoubleClique.Island.LiveCore.BinWork
