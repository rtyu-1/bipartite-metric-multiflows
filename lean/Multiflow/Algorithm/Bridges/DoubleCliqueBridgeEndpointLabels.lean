import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTightReply
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTightLabels

/-! All tight gate labels from at most five actual augmented-shore queries
per color. A single near-optimal feasible stock answers each queried root. -/
namespace Multiflow.DoubleClique.Island.BridgeTightLabels

open BridgeRepair BridgeTightAugmentation EdgePriceQuery OptimizedPricing
attribute [local irreducible] BridgeTightAugmentation.run PhysicalPricing.reply
open private partner tag from Multiflow.Existence.Bridges.DoubleCliqueBridgeTightAugmentation
open private shore_noDirect from Multiflow.Existence.Bridges.DoubleCliqueBridgeTagOptimum

variable {n m : ℕ} {G : Network n m}

private theorem partner_total {w : Fin G.nV} (t : Terminal n m) (F : Stock (child G w t))
    (nn : ∀ z ∈ F, 0 ≤ z.2) (U : Finset (Terminal n m)) :
    ∑ z ∈ U, partnerMass t F z ≤ load F tag := by
  induction F with
  | nil => simp [partnerMass,load]
  | cons a F ih =>
    have rest := ih (fun z hz => nn _ (.tail _ hz))
    have pos := nn a List.mem_cons_self
    have row (z) : partnerMass t (a::F) z =
        (if a.1.uses tag ∧ partner t a.1=z then a.2 else 0) + partnerMass t F z := rfl
    rw [Finset.sum_congr rfl (fun z _ => row z),Finset.sum_add_distrib]
    change _ ≤ (if a.1.uses tag then a.2 else 0) + load F tag
    apply add_le_add _ rest
    by_cases hit : a.1.uses tag=true
    · by_cases hu : partner t a.1∈U <;> simp [hit,hu,pos]
    · simp [hit]

/-- No unit tag edge can carry more than a third of a unit to three distinct
terminals. This bound applies even to a nonoptimal feasible flow. -/
private theorem heavy_count {w : Fin G.nV} (t : Terminal n m) (F : Stock (child G w t))
    (nn : ∀ z ∈ F, 0 ≤ z.2) (unit : load F tag ≤ 1) :
    ((Finset.univ : Finset (Terminal n m)).filter (fun z => 1/3 < partnerMass t F z)).card ≤ 2 := by
  classical
  let U := (Finset.univ : Finset (Terminal n m)).filter (fun z => 1/3 < partnerMass t F z)
  change U.card ≤ 2
  by_contra! large
  have mem : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := mem
  have gt (i) (hi : i∈U) : (1:ℝ)/3 < partnerMass t F i := (Finset.mem_filter.mp hi).2
  have strict := Finset.sum_lt_sum (s:=U) (fun i hi => (gt i hi).le) ⟨z,hz,gt z hz⟩
  have upper := (partner_total t F nn U).trans unit
  have card : (3:ℝ) ≤ U.card := by exact_mod_cast large
  simp only [Finset.sum_const,nsmul_eq_mul] at strict
  linarith

private def two {A : Type} (d : A) : List A → A × A
  | [] => (d,d)
  | [a] => (a,a)
  | a::b::_ => (a,b)

private theorem mem_two {A : Type} (d : A) (l : List A) (size : l.length ≤ 2)
    (z : A) (mem : z∈l) : z=(two d l).1 ∨ z=(two d l).2 := by
  match l with
  | [] => simp at mem
  | [a] => simpa [two] using mem
  | a::b::bs =>
    have empty : bs=[] := List.length_eq_zero_iff.mp (by simpa using size)
    simpa [two,empty] using mem

private def names (n m : ℕ) (left : Bool) : List (Terminal n m) :=
  if left then (List.finRange n).map Sum.inl else (List.finRange m).map Sum.inr

private theorem names_nodup (left : Bool) : (names n m left).Nodup := by
  cases left
  · exact (List.nodup_finRange m).map Sum.inr_injective
  · exact (List.nodup_finRange n).map Sum.inl_injective

private theorem names_mem (left : Bool) (t : Terminal n m) : t∈names n m left ↔ t.isLeft=left := by
  cases left <;> cases t <;> simp [names,Sum.isLeft]

private def allNames (n m : ℕ) := names n m true ++ names n m false

private theorem all_nodup : (allNames n m).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨names_nodup _,names_nodup _,?_⟩
  intro z red blue
  have r := (names_mem true z).mp red
  have b := (names_mem false z).mp blue
  simp [r] at b

private theorem all_mem (z : Terminal n m) : z ∈ allNames n m := by
  simp only [allNames,List.mem_append,names_mem]
  cases z.isLeft <;> simp

private noncomputable def candidates {w : Fin G.nV} (t : Terminal n m) (F : Stock (child G w t)) :=
  (allNames n m).filter (fun z => decide (1/3 < partnerMass t F z))

private noncomputable def reply (base : ℝ) {w : Fin G.nV}
    (read : (t : Terminal n m) → Stock (child G w t)) (t : Terminal n m) : Option (Terminal n m × Terminal n m) :=
  let F := read t
  if value F ≤ base then none else some (two t (candidates t F))

/-- The first list contains the tight roots in this color. The second lists
the physical augmentations queried by the classifier, including any retries. -/
noncomputable def endpoint (s : Fin G.nE → ℕ) {w : Fin G.nV}
    (read : (t : Terminal n m) → Stock (child G w t)) (left : Bool) :=
  classify (names n m left) (reply (terminalCeiling G s) read)

/-- Lemma B.5, bridge endpoint case. The oracle may return any feasible
path stock within doubled error ε of the augmented optimum. The result is
complete for every root, with at most five queries of the specified color. -/
theorem all_tight_labels (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (nd : NoSleeves.NoDirect c) (eu : InnerEuler G c) (single : minimizers G c = {SaturatedCenter.pin G})
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (g : Bool) (read : (t : Terminal n m) → Stock (child G (gateVertex e g) t))
    (feas : ∀ t, Feasible _ (capacity c e side (gateVertex e g) t) (read t))
    (ε : ℝ) (small : ε<2/9)
    (near : ∀ t, (BoundedQuery.value (G:=child G (gateVertex e g) t) hn hm
      (capacity c e side (gateVertex e g) t) : ℝ) - 2*value (read t) ≤ ε)
    (left : Bool) :
    let w := gateVertex (G:=G) e g
    let s := shoreCapacity G c e side (side w)
    let out := endpoint s read left
    out.2.length ≤ 5 ∧ (∀ t∈out.2,t.isLeft=left) ∧
      ∀ t, t∈out.1 ↔ t.isLeft=left ∧ Tight s w t := by
  let w := gateVertex (G:=G) e g
  let s := shoreCapacity G c e side (side w)
  let W := terminalCeiling G s
  have center := shore_center c nd eu single e unit ord side across closed (side w)
  have gate : CutParity.Ordinary G w := by cases g <;> first | exact ord.1 | exact ord.2
  have centerPrice : pinnedCost s (SaturatedCenter.pin G)=W :=
    NoSleeves.center_cost s (shore_noDirect c nd e side _) _ (fun _ => SaturatedCenter.pin_ordinary)
  have atFree (t) (free : ¬Tight s w t) : 2*(W+1-value (read t)) ≤ ε := by
    have even := (child_certificate hn hm c nd eu single e unit ord side across closed g t free).1
    obtain ⟨⟨F,opt,eq⟩,_⟩ := BoundedQuery.physical_optimum (G:=child G w t) hn hm (capacity c e side w t)
    have val := tagged_value c nd e side w gate t even center free (pinned_minmax _ hn hm) F opt
    change value F=W+1 at val
    have approx := near t
    rw [eq,val] at approx
    linarith
  have detect (t) : reply W read t=none ↔ Tight s w t := by
    by_cases h : Tight s w t
    · obtain ⟨v,vm,root⟩ := h
      have fee : gateFee (v.val w) t = 0 := by rw [root]; simp [gateFee,(siteDist_eq_zero _ _).mpr rfl]
      have cheap := (mem_minimizers _ _).mp vm (SaturatedCenter.pin G)
      have A := weakDuality (pinned_admissible (G:=child G w t) v.val v.property) (feas t)
      change value (read t) ≤ pinnedCost (G:=child G w t) (capacity c e side w t) v at A
      rw [child_price,fee,add_zero] at A
      have paid : value (read t) ≤ W := A.trans (cheap.trans_eq centerPrice)
      simp [reply,paid,show Tight s w t from ⟨v,vm,root⟩]
    · have gap := atFree t h
      have paid : ¬value (read t)≤W := by linarith
      simp [reply,paid,h]
  have covered (t) (a b : Terminal n m) (ans : reply W read t=some (a,b)) (z)
      (color : z.isLeft=t.isLeft) (tight : Tight s w z) : z=a ∨ z=b := by
    have free : ¬Tight s w t := fun h => by simpa [ans] using (detect t).mpr h
    have large := heavy_of_near c nd e side w gate t z center free tight color (read t) (feas t) ε small (atFree _ free)
    have unitCap : load (read t) tag ≤ 1 := by simpa [capacity,tag] using (feas t).2 tag
    let rows := candidates t (read t)
    have size : rows.length ≤ 2 := by
      have eqset : rows.toFinset = Finset.univ.filter (fun z => 1/3 < partnerMass t (read t) z) := by
        ext z
        simp only [rows,candidates,List.mem_toFinset,List.mem_filter,all_mem,true_and,decide_eq_true_eq,
          Finset.mem_filter,Finset.mem_univ]
      have nd : rows.Nodup := all_nodup.filter _
      rw [← List.toFinset_card_of_nodup nd,eqset]
      exact heavy_count t (read t) (feas t).1 unitCap
    have mem : z∈rows := List.mem_filter.mpr ⟨all_mem _,decide_eq_true large⟩
    have matchPair : two t rows=(a,b) := by
      by_cases paid : value (read t) ≤ W
      · simp [reply,paid] at ans
      · simpa only [reply,if_neg paid,Option.some.injEq,rows] using ans
    exact (mem_two t rows size z mem).imp (fun h => h.trans (congrArg Prod.fst matchPair))
      (fun h => h.trans (congrArg Prod.snd matchPair))
  obtain ⟨count,tests,all⟩ := classify_spec (names n m left) (names_nodup left) (reply W read)
    (Tight s w) (fun t _ => detect t) (fun t ht a b ans z hz tight =>
      covered t a b ans z (((names_mem left z).mp hz).trans ((names_mem left t).mp ht).symm) tight)
  exact ⟨count,fun t ht => (names_mem left t).mp (tests t ht),
    fun t => (all t).trans (and_congr_left fun _ => names_mem left t)⟩

private theorem min_gap (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ)
    (f : Pinned G) (F : Stock G) (optimal : f∈minimizers G d)
    (gap : (bill d f : ℝ)-2*value F < 1/5) :
    (BoundedQuery.value (G:=G) hn hm d : ℝ)-2*value F ≤ 1/5 := by
  let b := BoundedQuery.labels (G:=G) hn hm d
  have mb := BoundedQuery.labels_minimize (G:=G) hn hm d
  have eq : bill d f=BoundedQuery.value (G:=G) hn hm d :=
    ((minimum_iff d f).mp optimal b).antisymm ((minimum_iff d b).mp mb f)
  rw [←eq]
  exact gap.le

private theorem run_near (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    (BoundedQuery.value (G:=G) hn hm d : ℝ)-2*value (runStock (G:=G) hn hm d) ≤ 1/5 :=
  min_gap hn hm d (run (G:=G) hn hm d).label (runStock (G:=G) hn hm d)
    (run_spec (G:=G) hn hm d).1 (run_spec (G:=G) hn hm d).2.2

/-- The first list gives all tight labels of the chosen color using the actual
bounded sparse solver. The baseline is computed from terminal degrees. -/
theorem sparse_endpoint (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (nd : NoSleeves.NoDirect c) (eu : InnerEuler G c) (single : minimizers G c = {SaturatedCenter.pin G})
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (g left : Bool) :
    let w := gateVertex (G:=G) e g
    let s := shoreCapacity G c e side (side w)
    let read := fun t => runStock (G:=child G w t) hn hm (capacity c e side w t)
    let out := endpoint s read left
    out.2.length ≤ 5 ∧ (∀ t∈out.2,t.isLeft=left) ∧
      ∀ t, t∈out.1 ↔ t.isLeft=left ∧ Tight s w t :=
  let w := gateVertex (G:=G) e g
  let read := fun t => runStock (G:=child G w t) hn hm (capacity c e side w t)
  all_tight_labels hn hm c nd eu single e unit ord side across closed g read
    (fun t => (run_spec (G:=child G w t) hn hm (capacity c e side w t)).2.1)
    (1/5) (by norm_num) (fun t => run_near (G:=child G w t) hn hm (capacity c e side w t)) left

private def partnerUnits {w : Fin G.nV} (t : Terminal n m)
    (ps : GeneratorAssembly.Counts (child G w t)) (z : Terminal n m) : ℕ :=
  (ps.map fun a => if a.1.uses tag ∧ partner t a.1=z then a.2 else 0).sum

private theorem partner_decode {w : Fin G.nV} (t : Terminal n m)
    (ps : GeneratorAssembly.Counts (child G w t)) (k : ℕ) (z : Terminal n m) :
    partnerMass t (scale (1/5) (GeneratorAssembly.interpret k ps)) z =
      (partnerUnits t ps z : ℝ)/k/5 := by
  induction ps with
  | nil => simp [partnerMass,scale,GeneratorAssembly.interpret,partnerUnits]
  | cons p ps ih =>
    have consEq : partnerMass t (scale (1/5) (GeneratorAssembly.interpret k (p::ps))) z =
        (if p.1.uses tag ∧ partner t p.1=z then 1/5*((p.2:ℝ)/k) else 0) +
        partnerMass t (scale (1/5) (GeneratorAssembly.interpret k ps)) z := rfl
    rw [consEq,ih]
    change _ = (( (if p.1.uses tag ∧ partner t p.1=z then p.2 else 0) + partnerUnits t ps z : ℕ) : ℝ)/k/5
    by_cases h : p.1.uses tag ∧ partner t p.1=z
    · rw [if_pos h,if_pos h,Nat.cast_add,add_div,add_div]
      ring
    · rw [if_neg h,if_neg h,zero_add,zero_add]

/-- Executable read of one physical sparse answer. The stock, terminal loads,
and gate decisions are evaluated by rational arithmetic on the path counts. -/
private def countsReply {w : Fin G.nV} (t : Terminal n m) (base k : ℕ)
    (ps : GeneratorAssembly.Counts (child G w t)) : Option (Terminal n m × Terminal n m) :=
  if (RawPaths.rewardUnits ps : ℚ)/k/5 ≤ base then none else
    let rows := (allNames n m).filter (fun z => decide ((1:ℚ)/3 < (partnerUnits t ps z : ℚ)/k/5))
    some (two t rows)

private theorem countsReply_spec {w : Fin G.nV} (t : Terminal n m) (base k : ℕ)
    (ps : GeneratorAssembly.Counts (child G w t)) :
    let F := scale (1/5) (GeneratorAssembly.interpret k ps)
    countsReply t base k ps = if value F ≤ (base:ℝ) then none else some (two t (candidates t F)) := by
  let F := scale (1/5) (GeneratorAssembly.interpret k ps)
  have v : value F = (RawPaths.rewardUnits ps : ℝ)/k/5 := by
    rw [show F = scale (1/5) (GeneratorAssembly.interpret k ps) from rfl,value_scale,RawPaths.value_interpret]
    ring
  have eqv : ((RawPaths.rewardUnits ps : ℚ)/k/5 ≤ base) ↔ value F ≤ base := by
    rw [v,← Rat.cast_le (K:=ℝ) (p:= (RawPaths.rewardUnits ps:ℚ)/k/5) (q:= (base:ℚ))]
    push_cast
    rfl
  have mass (z) : ((1:ℚ)/3 < (partnerUnits t ps z:ℚ)/k/5) ↔ 1/3 < partnerMass t F z := by
    rw [show F = scale (1/5) (GeneratorAssembly.interpret k ps) from rfl,partner_decode,← Rat.cast_lt (K:=ℝ)
      (p:= (1:ℚ)/3) (q:= (partnerUnits t ps z:ℚ)/k/5)]
    push_cast
    rfl
  change countsReply t base k ps = if value F ≤ (base:ℝ) then _ else _
  simp only [countsReply,eqv,mass,candidates]
  rfl

private def readCounts (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (w : Fin G.nV) (base : ℕ) (t : Terminal n m) :
    Option (Terminal n m × Terminal n m) :=
  let a := run (G:=child G w t) hn hm (capacity c e side w t)
  countsReply t base a.den a.paths

private theorem readCounts_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (w : Fin G.nV) (base : ℕ) (t : Terminal n m) :
    readCounts hn hm c e side w base t = reply (base:ℝ)
      (fun z => runStock (G:=child G w z) hn hm (capacity c e side w z)) t :=
  countsReply_spec t base _ _

/-- Run the endpoint classifier on the physical instance. This function calls
the sparse solver only at the roots recorded in the second output list. -/
def runEndpoint (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (g left : Bool) :
    List (Terminal n m) × List (Terminal n m) :=
  let w := gateVertex (G:=G) e g
  let s := BridgeRouting.bankCapacity c e side g
  let base := ∑ t, degree G s (G.terminal t)
  classify (names n m left) (readCounts hn hm c e side w base)

/-- The executable classifier returns all and only tight labels of the color.
Its trace contains at most five queries, all made at roots of that color. -/
theorem runEndpoint_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (nd : NoSleeves.NoDirect c) (eu : InnerEuler G c) (single : minimizers G c = {SaturatedCenter.pin G})
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (g left : Bool) :
    let w := gateVertex (G:=G) e g
    let s := shoreCapacity G c e side (side w)
    let out := runEndpoint hn hm c e side g left
    out.2.length ≤ 5 ∧ (∀ t∈out.2,t.isLeft=left) ∧
      ∀ t, t∈out.1 ↔ t.isLeft=left ∧ Tight s w t := by
  have h := sparse_endpoint hn hm c nd eu single e unit ord side across closed g left
  dsimp only [runEndpoint]
  rw [BridgeRouting.bankCapacity_eq]
  simp_rw [funext (readCounts_spec hn hm c e side _ _)]
  simpa [endpoint,terminalCeiling] using h

end Multiflow.DoubleClique.Island.BridgeTightLabels
