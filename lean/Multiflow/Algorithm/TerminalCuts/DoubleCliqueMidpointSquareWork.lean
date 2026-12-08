import Multiflow.Complexity.Recursion.DoubleCliqueRoadEmit
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule

/-! Actual bounded scalar-query charges for the two-pole elimination, including four-bank midpoint problems.
A singleton suppression uses the parent price without a callback. -/
namespace Multiflow.DoubleClique.Island.MidpointSquareWork
open AlgorithmArithmeticSparse OptimizedPricing TwoSide.SmallPartDriver
open private scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
variable {r : Nat} [NeZero r] {G : Network 2 r}

private abbrev price (H : Network 2 r) := BoundedQuery.scalarReport (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r))
private abbrev scalar (H : Network 2 r) := BoundedQuery.value (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r))
/-- A pricing call repeatedly reads its graph's endpoints. Build the
candidate's ordered endpoint table once from the current roads. -/
def indexedTopology (G : Network 2 r) (rs : List (Road G)) : Network 2 r :=
  let pairs := (rs.map fun p => (p.left,p.right)).toArray
  {topology G rs with edge := fun i => pairs[i.val]'(by change i.val < (rs.map _).toArray.size;rw [List.size_toArray,List.length_map];exact i.isLt)}

omit [NeZero r] in
theorem indexedTopology_eq (G : Network 2 r) (rs : List (Road G)) :
    indexedTopology G rs=topology G rs := by
  simp [indexedTopology,topology,List.get_eq_getElem]

private def tablePrice (H : Network 2 r) : Work ℕ := price H (fun _ => 1)

private theorem tablePrice_eq (rs : List (Road G)) : tablePrice (indexedTopology G rs)=price (topology G rs) (fun _ => 1) :=
  congrArg tablePrice (indexedTopology_eq G rs)

private def scan (base : Nat) : List (List (Road G)) → Work (Option (List (Road G)))
  | [] => ⟨none,0⟩
  | rs :: rest =>
    let q := tablePrice (indexedTopology G rs)
    if q.value=base then ⟨some rs,q.ops⟩ else
      let tail := scan base rest
      ⟨tail.value,q.ops+tail.ops⟩

private def choose (base : Nat) : List (List (Road G)) → Work (Option (List (Road G)))
  | [rs] => ⟨some rs,0⟩
  | choices => scan base choices

private theorem scan_eq (base : Nat) (cs : List (List (Road G))) :
    (scan base cs).value = cs.find? (fun rs => scalar (topology G rs) (fun _ => 1) == base) := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : scalar (topology G x) (fun _ => 1)=base <;>
      simp [scan,tablePrice_eq,List.find?_cons,BoundedQuery.scalarReport_value,h,ih]

omit [NeZero r] in
private theorem option_size (rs : List (Road G)) (v : Fin G.nV) (o : Ordinary G v) {qs}
    (mem : qs ∈ options rs v o) : qs.length ≤ rs.length+2 := by
  let out := rs.filter fun p => p.left != v && p.right != v
  have bound : out.length ≤ rs.length := List.length_filter_le _ _
  have join (a b : Σ u, Trail G v u) : (connect o a b).length ≤ 1 := by
    unfold connect
    split <;> simp
  unfold options at mem
  dsimp only [out] at bound
  split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  · subst qs;omega
  · rename_i a b _; subst qs; simp only [List.length_append];have := join a b;omega
  · rename_i a b c d _
    rcases mem with rfl | rfl | rfl <;> simp only [List.length_append]
    · have := join a b;have := join c d;omega
    · have := join a c;have := join b d;omega
    · have := join a d;have := join b c;omega

private abbrev limit (s : Nat) := PersistentCost.query s * ForkPhaseSchedule.multiplier s

private theorem scan_bound (base S : Nat) (cs : List (List (Road G)))
    (size : ∀ rs ∈ cs, 1 + G.nV + rs.length ≤ S) :
    (scan base cs).ops ≤ cs.length * limit S := by
  induction cs with
  | nil => simp [scan]
  | cons x xs ih =>
    have a := scalar_le (G:=topology G x) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) _ (fun _ => le_rfl)
      (size x List.mem_cons_self) (Nat.le_refl S)
    change (price (topology G x) (fun _ => 1)).ops ≤ limit S at a
    have tail := ih (fun r mem => size r (List.mem_cons_of_mem _ mem))
    simp only [scan,tablePrice_eq,List.length_cons,Nat.succ_mul]
    split <;> dsimp only <;> omega

private theorem chosen_mem (base : Nat) (cs : List (List (Road G))) {qs}
    (found : (choose base cs).value=some qs) : qs∈cs := by
  unfold choose at found
  split at found
  · simp_all
  · exact List.mem_of_find?_eq_some ((scan_eq _ _).symm.trans found)

private theorem choose_bound (base S : Nat) (cs : List (List (Road G)))
    (size : ∀ rs ∈ cs, 1 + G.nV + rs.length ≤ S) :
    (choose base cs).ops ≤ cs.length * limit S := by
  unfold choose
  split
  · exact Nat.zero_le _
  · exact scan_bound _ _ _ size

private structure Detail (α : Type) where
  value : α
  ops : Nat
  localOps : Nat

/-- Inspecting a terminal costs one root sweep. At an ordinary vertex
all at-left searches and reversals, copying up to three alternatives,
and building the three ordered endpoint tables use linear road volume. -/
private def nodeFee (rs : List (Road G)) := 8*(r+3)+80*(RoadEmit.volume rs+1)

private def run (base : Nat) : List (Fin G.nV) → List (Road G) → Detail (Option (GeneratorAssembly.Counts G))
  | [],rs => let out := RoadEmit.scan rs;⟨out.value,0,out.ops⟩
  | v::vs,rs =>
    if o : Ordinary G v then
      let q := choose base (options rs v o)
      let localFee := nodeFee rs
      match q.value with
      | none => ⟨none,q.ops,localFee⟩
      | some child => let t := run base vs child; ⟨t.value,q.ops+t.ops,localFee+t.localOps⟩
    else
      let t := run base vs rs
      ⟨t.value,t.ops,8*(r+3)+t.localOps⟩

private theorem run_eq (base : Nat) (vs : List (Fin G.nV)) (rs : List (Road G)) :
    (run base vs rs).value = reduce scalar base vs rs := by
  induction vs generalizing rs with
  | nil => exact RoadEmit.scan_value rs
  | cons v vs ih =>
    rw [run,reduce]
    by_cases o : Ordinary G v
    · simp only [dif_pos o]
      generalize options rs v o = cs
      cases cs with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => exact ih x
        | cons y ys =>
          simp only [choose,scan_eq]
          cases (x::y::ys).find? (fun rs => scalar (topology G rs) (fun _ => 1) == base) with
          | none => rfl
          | some child => exact ih child
    · simpa only [dif_neg o] using ih rs

private theorem run_bound (base S : Nat) (vs : List (Fin G.nV)) (rs : List (Road G))
    (room : 1+G.nV+rs.length+2*vs.length≤S) :
    (run base vs rs).ops ≤ vs.length*(3*limit S) := by
  induction vs generalizing rs with
  | nil => simp [run]
  | cons v vs ih =>
    simp only [List.length_cons] at room ⊢
    rw [run]
    simp only [Nat.add_mul,Nat.one_mul]
    split <;> rename_i o
    · let cs := options rs v o
      have childroom (c) (hc : c ∈ cs) : 1+G.nV+c.length+2*vs.length≤S := by
        have := option_size rs v o hc;omega
      have cost := (choose_bound base S cs (fun c h => by have := childroom c h;omega)).trans
        (Nat.mul_le_mul_right _ (options_le rs v o))
      change (match (choose base cs).value with
        | none => ⟨none,(choose base cs).ops,nodeFee rs⟩
        | some c => ⟨(run base vs c).value,(choose base cs).ops+(run base vs c).ops,nodeFee rs+(run base vs c).localOps⟩ :
          Detail (Option (GeneratorAssembly.Counts G))).ops ≤ _
      cases hit : (choose base cs).value with
      | none => exact cost.trans (by omega)
      | some child =>
        have tail := ih child (childroom child (chosen_mem base cs hit))
        dsimp;omega
    · exact (ih rs (by omega)).trans (by omega)

/-- Reuse the cached objective and record the charges of the pairing probes
that were evaluated. All query graphs fit in 1 + 3V + E physical slots. -/
def solve (G : Network 2 r) (c : Fin G.nE → Nat) (base : Nat) :=
  let ans := run base (List.finRange G.nV) (initial G c)
  (⟨ans.value,ans.ops⟩ : Work (Option (GeneratorAssembly.Counts G)))

theorem result (G : Network 2 r) (c : Fin G.nE → Nat) (base : Nat) :
    (solve G c base).value = reduce scalar base (List.finRange G.nV) (initial G c) :=
  run_eq _ _ _

theorem scalarOps_bound (G : Network 2 r) (c : Fin G.nE → Nat) (base : Nat) :
    (solve G c base).ops ≤ G.nV*(3*limit (1+3*G.nV+G.nE)) := by
  have init : (initial G c).length ≤ G.nE := by
    exact (List.length_filterMap_le ..).trans_eq List.length_finRange
  have h := run_bound base (1+3*G.nV+G.nE) (List.finRange G.nV) (initial G c)
    (by simp only [List.length_finRange];omega)
  simpa [solve] using h

/-- Both arithmetic accounts share the same selected road histories. -/
def measured (G : Network 2 r) (c : Fin G.nE→ℕ) (base : ℕ) : Work (Option (GeneratorAssembly.Counts G)) :=
  let ans := run base (List.finRange G.nV) (initial G c)
  ⟨ans.value,ans.ops+ans.localOps+8*(G.nE+G.nV+1)⟩

theorem measured_value (G : Network 2 r) (c : Fin G.nE→ℕ) (base : ℕ) :
    (measured G c base).value=(solve G c base).value := rfl

private theorem local_bound (base : ℕ) (vs : List (Fin G.nV)) (rs : List (Road G)) (vol : RoadEmit.volume rs≤G.nE) :
    (run base vs rs).localOps≤vs.length*(8*(r+3)+80*(G.nE+1))+
      G.nE*(8*(r+3)+8*G.nE+G.nV+5) := by
  induction vs generalizing rs with
  | nil =>
    have last := RoadEmit.scan_work rs
    have B := Nat.mul_le_mul vol (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 8 vol) (8*(r+3))) G.nV) 5)
    simpa using last.trans B
  | cons v vs ih =>
    rw [run,List.length_cons]
    simp only [Nat.add_mul,Nat.one_mul]
    split
    · rename_i o
      let cs := options rs v o
      have fee : nodeFee rs≤8*(r+3)+80*(G.nE+1) := Nat.add_le_add_left
        (Nat.mul_le_mul_left 80 (Nat.add_le_add_right vol 1)) _
      cases found : (choose base cs).value with
      | none =>
        dsimp only;omega
      | some a =>
        have size := (RoadEmit.volume_option rs v o (chosen_mem base cs found)).trans vol
        have tail := ih a size
        dsimp only;omega
    · have tail := ih rs vol;dsimp;omega

theorem measured_ops (G : Network 2 r) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1) (base : ℕ) :
    (measured G c base).ops≤(solve G c base).ops+256*(G.nV+G.nE+1)^2 := by
  have h := local_bound (G:=G) base (List.finRange G.nV) (initial G c) (RoadEmit.volume_initial c unit)
  simp only [List.length_finRange] at h
  have t : 2+r≤G.nV := SparseNewton.QueryBudget.terminal_count G
  have t' := Nat.mul_le_mul_left G.nV t
  have e' := Nat.mul_le_mul_left G.nE t
  unfold measured solve
  dsimp only
  nlinarith

end Multiflow.DoubleClique.Island.MidpointSquareWork
