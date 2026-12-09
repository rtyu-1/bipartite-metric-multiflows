import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichShore
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeCountStep
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! A rich shore has two constant natural minimizing pins. Their combined
cost is twice the center cost, because every active terminal arm lies in
the metric interval of the two roots. Thus a full tight-root LP sweep is
unnecessary when deciding whether the large shore is rich. -/
namespace Multiflow.DoubleClique.Island.BridgeConstantPair

open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton.Prepared
open BridgeRouting GateQuery EdgePriceQuery BridgeRepair BridgeSew
open private roots from Multiflow.Algorithm.Bridges.DoubleCliqueGateQuery
variable {n m : ℕ} {G : Network n m}

private abbrev Cache (G : Network n m) := Vector (Option (Terminal n m)) G.nV

private def assign (tab : Cache G) (z : Site n m) (v : Fin G.nV) : Site n m :=
  match tab[v.val] with
  | some t => natural t
  | none => z

private def constant (tab : Cache G) (spec : tab=owners G) (z : Site n m) : Pinned G :=
  ⟨assign tab z,fun t => by simp [assign,spec,(owner_some G _ t).mpr rfl]⟩

private theorem at_ordinary (z : Site n m) {v} (h : CutParity.Ordinary G v) :
    (constant (owners G) rfl z).val v=z := by
  have empty := (owner_none G v).mpr (fun ⟨t,eq⟩ => h t eq.symm)
  simp [constant,assign,empty]

private theorem center_eq : constant (owners G) rfl .center = SaturatedCenter.pin G := by
  apply Subtype.ext
  funext v
  by_cases k : ∃ t,v=G.terminal t
  · obtain ⟨t,rfl⟩ := k
    rw [(constant _ _ _).property,(SaturatedCenter.pin G).property]
  · have ord : CutParity.Ordinary G v := fun t h => k ⟨t,h⟩
    rw [at_ordinary _ ord,SaturatedCenter.pin_ordinary ord]

private theorem sum_bill (c : Fin G.nE → ℕ) (s t : Terminal n m)
    (on : ∀ j x r,G.Joins j x (G.terminal r) → 0<c j → dist s r+dist t r=2) :
    bill c (constant (owners G) rfl (natural s)) + bill c (constant (owners G) rfl (natural t)) =
      2*bill c (SaturatedCenter.pin G) := by
  let p (z : Site n m) := constant (owners G) rfl z
  rw [← center_eq]
  unfold bill edgeLength
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases live : 0<c j
  · have mixed (x r) (xo : CutParity.Ordinary G x) (jr : G.Joins j x (G.terminal r)) :
        siteDist ((p (natural s)).val x) ((p (natural s)).val (G.terminal r)) +
        siteDist ((p (natural t)).val x) ((p (natural t)).val (G.terminal r)) =
        2*siteDist ((p .center).val x) ((p .center).val (G.terminal r)) := by
      have h := on j x r jr live
      have naturalCenter : siteDist .center (natural r)=2 := by cases r <;> rfl
      simp only [p,at_ordinary _ xo,(constant _ _ _).property,natural_distance,naturalCenter]
      omega
    change c j * siteDist ((p (natural s)).val _) ((p (natural s)).val _) +
      c j * siteDist ((p (natural t)).val _) ((p (natural t)).val _) =
      2*(c j * siteDist ((p .center).val _) ((p .center).val _))
    rw [←Nat.mul_add,Nat.mul_left_comm]
    apply congrArg (c j * ·)
    by_cases a : ∃ r,(G.edge j).1=G.terminal r
    · obtain ⟨r,ar⟩ := a
      by_cases b : ∃ v,(G.edge j).2=G.terminal v
      · obtain ⟨v,bv⟩ := b
        simp only [ar,bv,(p _).property,two_mul]
      · have ord : CutParity.Ordinary G (G.edge j).2 := fun v eq => b ⟨v,eq⟩
        have h := mixed _ r ord (.inr (Prod.ext ar rfl))
        simpa only [ar,siteDist_symm (p _ |>.val (G.terminal r))] using h
    · have oa : CutParity.Ordinary G (G.edge j).1 := fun r eq => a ⟨r,eq⟩
      by_cases b : ∃ v,(G.edge j).2=G.terminal v
      · obtain ⟨v,bv⟩ := b
        simpa only [bv] using mixed _ v oa (.inl (Prod.ext rfl bv))
      · have ob : CutParity.Ordinary G (G.edge j).2 := fun v eq => b ⟨v,eq⟩
        simp only [p,at_ordinary _ oa,at_ordinary _ ob]
        rw [natural_self,natural_self]
        rfl
  · simp [Nat.eq_zero_of_not_pos live]

private theorem both_min (c : Fin G.nE → ℕ) (center : SaturatedCenter.pin G∈minimizers G c) (s t : Terminal n m)
    (on : ∀ j x r,G.Joins j x (G.terminal r) → 0<c j → dist s r+dist t r=2) :
    constant (owners G) rfl (natural s)∈minimizers G c ∧ constant (owners G) rfl (natural t)∈minimizers G c := by
  have least := (minimum_iff c _).mp center
  have a := least (constant (owners G) rfl (natural s))
  have b := least (constant (owners G) rfl (natural t))
  have h := sum_bill c s t on
  exact ⟨(minimum_iff c _).mpr (fun f => (show _ ≤ bill c (SaturatedCenter.pin G) by omega).trans (least f)),
    (minimum_iff c _).mpr (fun f => (show _ ≤ bill c (SaturatedCenter.pin G) by omega).trans (least f))⟩

/-- The physical price of sending all ordinary vertices to the center. -/
def centerBill (G : Network n m) (c : Fin G.nE → ℕ) := bill c (constant (owners G) rfl .center)

theorem centerBill_eq (c : Fin G.nE → ℕ) (center : SaturatedCenter.pin G∈minimizers G c)
    (W : (Fin G.nE → ℕ) → ℕ) (correct : ExactValue G W) : centerBill G c=W c := by
  obtain ⟨f,optimal,eq⟩ := correct c
  have z : bill c (SaturatedCenter.pin G) = bill c f :=
    ((minimum_iff c _).mp center _).antisymm ((minimum_iff c _).mp optimal _)
  simp only [centerBill,center_eq,z]
  exact eq.symm

/-- No scalar LP is run here. The checker reads one owner table and
compares each constant natural pin's bill with the known center bill. -/
def candidates (G : Network n m) (c : Fin G.nE → ℕ) : Work (List (T n m)) :=
  let tab := ownerTable G
  let base := bill c (constant tab.value rfl .center)
  let good := (roots n m).filter fun t => bill c (constant tab.value rfl (natural t)) == base
  ⟨good,tab.ops+(n+m+1)*(12*G.nE+1)⟩

private theorem candidate_iff (c : Fin G.nE → ℕ) (center : SaturatedCenter.pin G∈minimizers G c)
    (t : T n m) : t∈(candidates G c).value ↔ constant (owners G) rfl (natural t)∈minimizers G c := by
  have root : t∈roots n m := by cases t <;> simp [roots]
  simp only [candidates,List.mem_filter,root,true_and,beq_iff_eq,←show (ownerTable G).value=owners G from rfl,
    center_eq,minimum_iff]
  have bot := (minimum_iff c _).mp center
  constructor
  · exact fun h f => h.trans_le (bot f)
  · exact fun h => (h _).antisymm (bot _)

/-- For an actual tight pair, both constants attain the center cost.
Consequently the inexpensive candidate list contains every rich pair. -/
theorem covered (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (one : ∀ j,stock j=1) (conn : NoSleeves.Connected stock)
    (dual : PinnedDuality G) (e : Fin G.nE) (v w : Fin G.nV) (join : G.Joins e v w)
    (ov : CutParity.Ordinary G v) (ow : CutParity.Ordinary G w) (side : Fin G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (s t : Terminal n m) (apart : dist s t=2)
    (fs : ∃ f∈minimizers G (shoreCapacity G stock e side (side w)),f.val w=natural s)
    (gt : ∃ g∈minimizers G (shoreCapacity G stock e side (side w)),g.val w=natural t) :
    let c := shoreCapacity G stock e side (side w)
    s∈(candidates G c).value ∧ t∈(candidates G c).value := by
  obtain ⟨f,fm,fv⟩ := fs
  obtain ⟨g,gm,gv⟩ := gt
  have dims : IsOrdinaryEdge G e ∧ side (G.edge e).1 ≠ side (G.edge e).2 := by
    rcases join with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
    · exact ⟨⟨ov,ow⟩,sep⟩
    · exact ⟨⟨ow,ov⟩,sep.symm⟩
  have center := shore_center stock nd even single e (one e) dims.1 side dims.2 closed (side w)
  have h := both_min _ center s t (rich_arm_interval stock nd even single one conn dual e v w join ov ow side sep
    closed s t apart f g fv gv fm gm)
  exact ⟨(candidate_iff _ center s).mpr h.1,(candidate_iff _ center t).mpr h.2⟩

theorem sound (c : Fin G.nE → ℕ) (center : SaturatedCenter.pin G∈minimizers G c) (v : Fin G.nV)
    (ord : CutParity.Ordinary G v) (t : T n m) (mem : t∈(candidates G c).value) :
    ∃ f∈minimizers G c,f.val v=natural t :=
  ⟨_,(candidate_iff _ center t).mp mem,at_ordinary _ ord⟩

end Multiflow.DoubleClique.Island.BridgeConstantPair
