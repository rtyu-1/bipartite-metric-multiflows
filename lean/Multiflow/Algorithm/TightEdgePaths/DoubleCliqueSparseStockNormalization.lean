import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueStockLanes
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedReduction
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneGenerator

/-! Coalesce every positive path numerator into its signed class, physical
edge, and orientation. The resulting unit-graph normalizer has a bounded
number of turn rows regardless of the common denominator. -/
namespace Multiflow.DoubleClique.StockLanes

open SparseTurns SparseTurns.SwitchGraph GeneratorAssembly RawPaths

variable {n m : ℕ} (G : Network n m)

private abbrev Cell := Class n m × Fin G.nE × Bool

private def index : Cell G ≃ Fin (LaneClass.count n m * (G.nE*2)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
    finProdFinEquiv)).trans finProdFinEquiv

private def cell (a : Record G) : Cell G := (a.source.1,a.edge,a.reverse)
private def src (i : Cell G) : Key G := (i.1,owner G (port G i.2.1 i.2.2))
private def dst (i : Cell G) : Key G := (i.1,owner G (port G i.2.1 (!i.2.2)))

private def row (i : Cell G) (w : ℕ) (pos : 0 < w) : Record G :=
  ⟨i.2.1,i.2.2,src G i,dst G i,w,pos⟩

private def addCells : List (Record G) → Vector ℕ (LaneClass.count n m * (G.nE*2)) × ℕ
  | [] => (Vector.replicate _ 0,0)
  | a::xs =>
    let (values,ops) := addCells xs
    let i := index G (cell G a)
    (values.set i.val (values[i.val] + a.units),ops+1)

/-- Exactly one numerator addition per input lane occurrence. -/
theorem coalesce_additions (xs : List (Record G)) : (addCells G xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (·+1) ih

private theorem get_addCells (xs : List (Record G)) (i : Fin (LaneClass.count n m * (G.nE*2))) :
    (addCells G xs).1[i.val] = (xs.map fun a => if index G (cell G a) = i then a.units else 0).sum := by
  induction xs with
  | nil => simp [addCells]
  | cons a xs ih =>
    let j := index G (cell G a)
    change ((addCells G xs).1.set j.val ((addCells G xs).1[j.val]+a.units))[i.val] = _
    by_cases h : j = i
    · subst i; simp [j,ih,Nat.add_comm]
    · have ne : j.val ≠ i.val := fun eq => h (Fin.ext eq)
      have hn : index G (cell G a) ≠ i := h
      simp [Vector.getElem_set,ne,Ne.symm ne,hn,ih]

private def emitCell (w : ℕ) (i : Cell G) : Option (Record G) :=
  if pos : 0 < w then some (row G i w pos) else none

/-- Store one row for every positive table entry; the table is filled once. -/
def compactWithCount (xs : List (Record G)) : List (Record G) × ℕ :=
  let (values,ops) := addCells G xs
  let records := (List.finRange (LaneClass.count n m * (G.nE*2))).filterMap fun i =>
    emitCell G values[i.val] ((index G).symm i)
  (records,ops)

def compact (xs : List (Record G)) : List (Record G) := (compactWithCount G xs).1

theorem compact_size (xs : List (Record G)) :
    (compact G xs).length ≤ LaneClass.count n m * (G.nE*2) := by
  exact (List.length_filterMap_le ..).trans_eq List.length_finRange

private theorem cells_work {R : Type*} [Semiring R] (xs : List (Record G)) (q : Cell G → R) :
    ((compact G xs).map fun a => q (cell G a) * a.units).sum =
      (xs.map fun a => q (cell G a) * a.units).sum := by
  let M := LaneClass.count n m * (G.nE*2)
  let val (i : Fin M) := (addCells G xs).1[i.val]
  have emit (is : List (Fin M)) :
      ((is.filterMap (fun i => emitCell G (val i) ((index G).symm i))).map
        (fun a => q (cell G a) * a.units)).sum =
        (is.map fun i => q ((index G).symm i) * val i).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      by_cases pos : 0 < val i
      · have picked : emitCell G (val i) ((index G).symm i) =
            some (row G ((index G).symm i) (val i) pos) := dif_pos pos
        simp only [List.filterMap_cons,picked,List.map_cons,List.sum_cons,ih]
        rfl
      · have zero : val i = 0 := by omega
        have dropped : emitCell G (val i) ((index G).symm i) = none := dif_neg pos
        simp only [List.filterMap_cons,dropped,List.map_cons,List.sum_cons,ih]
        simp [zero]
  change (((List.finRange M).filterMap (fun i => emitCell G (val i) ((index G).symm i))).map _).sum = _
  rw [emit,← List.ofFn_eq_map,Fin.sum_ofFn]
  simp only [val,get_addCells]
  clear emit val
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add,Finset.sum_add_distrib,ih]
    congr 1
    simp [Nat.cast_ite,mul_ite]

private def Shaped (a : Record G) := a.source = src G (cell G a) ∧ a.target = dst G (cell G a)

private theorem original_shape (ps : Counts G) (a : Record G) (ha : a ∈ lanes G ps) : Shaped G a :=
  ⟨Prod.ext rfl (sites G ps a ha).2.symm,Prod.ext (classes G ps a ha) (sites G ps a ha).1.symm⟩

private theorem compact_shape (xs : List (Record G)) (a : Record G) (ha : a ∈ compact G xs) : Shaped G a := by
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp ha
  unfold emitCell at hi
  split at hi
  · cases hi; exact ⟨rfl,rfl⟩
  · contradiction

private theorem marginal {α : Type*} [DecidableEq α] (ys : List (Record G)) (select : Record G → α)
    (select' : Cell G → α) (same : ∀ a ∈ ys, select a = select' (cell G a)) (j : α) :
    (ys.map fun a => if select a=j then a.units else 0).sum =
    (ys.map fun a => (if select' (cell G a)=j then 1 else 0)*a.units).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [same a ha]
  split <;> simp

private theorem incident_mass (ys : List (Record G)) (j : Key G) :
    mass (fun _ => true) (arrivals (PhysicalLane.uses G ys) j) =
      (ys.map fun a => if a.target=j then a.units else 0).sum ∧
    mass (fun _ => true) (departures (PhysicalLane.uses G ys) j) =
      (ys.map fun a => if a.source=j then a.units else 0).sum := by
  induction ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ys ih =>
    by_cases s : a.source=j <;> by_cases t : a.target=j <;>
      simp [mass,arrivals,departures,PhysicalLane.record,s,t] at ih ⊢ <;> exact ih

private theorem compact_balance (ps : Counts G) (j : Key G) (hj : j ∈ keys G) :
    mass (fun _ => true) (arrivals (PhysicalLane.uses G (compact G (lanes G ps))) j) =
    mass (fun _ => true) (departures (PhysicalLane.uses G (compact G (lanes G ps))) j) := by
  let xs := lanes G ps
  let ys := compact G xs
  have old := balance G ps j hj
  have s₀ := original_shape G ps
  have s₁ := compact_shape G xs
  rw [(incident_mass G xs j).1,(incident_mass G xs j).2] at old
  rw [(incident_mass G ys j).1,(incident_mass G ys j).2]
  rw [marginal G ys PhysicalLane.target (dst G) (fun a ha => (s₁ a ha).2) j,
      marginal G ys PhysicalLane.source (src G) (fun a ha => (s₁ a ha).1) j]
  rw [marginal G xs PhysicalLane.target (dst G) (fun a ha => (s₀ a ha).2) j,
      marginal G xs PhysicalLane.source (src G) (fun a ha => (s₀ a ha).1) j] at old
  exact (cells_work G xs (fun i => if dst G i = j then (1:ℕ) else 0)).trans
    (old.trans (cells_work G xs (fun i => if src G i = j then (1:ℕ) else 0)).symm)

private theorem compact_capacity (xs : List (Record G)) (p : Port G) :
    laneMass G (PhysicalLane.uses G (compact G xs)) p = laneMass G (PhysicalLane.uses G xs) p := by
  let q (i : Cell G) : ℕ := (if port G i.2.1 (!i.2.2)=p then 1 else 0) +
    (if port G i.2.1 i.2.2=p then 1 else 0)
  have same (ys : List (Record G)) :
      laneMass G (PhysicalLane.uses G ys) p = (ys.map fun a => q (cell G a) * a.units).sum := by
    simp only [laneMass,PhysicalLane.uses,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases s : port G a.edge a.reverse=p <;> by_cases t : port G a.edge (!a.reverse)=p <;>
      simp [cell,q,PhysicalLane.record,s,t,Nat.add_mul,Nat.two_mul]
  rw [same,same]; exact cells_work G xs q

private theorem compact_reward (ps : Counts G) (c : Class n m) (score : Terminal n m → ℝ) :
    laneReward G (compact G (lanes G ps)) Prod.fst (pin G) c score =
      laneReward G (lanes G ps) Prod.fst (pin G) c score := by
  let q (i : Cell G) := if i.1 = c then
    ((pin G (dst G i)).elim 0 score - (pin G (src G i)).elim 0 score) else 0
  have same (ys : List (Record G)) (sh : ∀ a ∈ ys, Shaped G a) :
      laneReward G ys Prod.fst (pin G) c score = (ys.map fun a => q (cell G a)*a.units).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    obtain ⟨s,t⟩ := sh a ha
    by_cases eq : a.source.1=c
    · simp only [eq,if_true,q,cell]
      rw [s,t]
      rfl
    · simp [eq,q,cell]
  rw [same _ (compact_shape G _),same _ (original_shape G _),cells_work]


/-- The actual greedy turn rows after coalescing the stock on unit edges. -/
def compactRows (ps : Counts G) :=
  laneRows G (compact G (lanes G ps)) (keys G) (compact_balance G ps)

private theorem compactRows_size (ps : Counts G) :
    (compactRows G ps).length ≤ 2 * (LaneClass.count n m * (G.nE * 2)) := by
  have raw := (reports_size _ (keys G) (keys_nodup G) (compact_balance G ps)).1
  have h : (compactRows G ps).length ≤ 2*(compact G (lanes G ps)).length := by
    simpa only [compactRows,laneRows,List.length_flatMap,PhysicalLane.uses,List.length_map] using raw
  exact h.trans (Nat.mul_le_mul_left 2 (compact_size G _))

open private emit from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueStockLanes

private theorem input_lanes_le (ps : Counts G) : (lanes G ps).length ≤ ps.length * G.nE := by
  have len (c : Class n m) (w : ℕ) (hp : 0 < w) (u : Fin G.nV)
      (xs : List (Fin G.nE × Fin G.nV)) : (emit G c w hp u xs).length = xs.length := by
    induction xs generalizing u with
    | nil => rfl
    | cons a xs ih => exact congrArg (·+1) (ih a.2)
  have bound (p : Route G) (w : ℕ) : (one G p w).length ≤ G.nE := by
    unfold one
    split
    · rw [len]
      simpa using (edges_nodup _ p.walksTo p.simple).length_le_card
    · simp
  induction ps with
  | nil => simp [lanes]
  | cons a ps ih =>
    change (one G a.1 a.2 ++ lanes G ps).length ≤ (ps.length+1)*G.nE
    rw [List.length_append,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bound _ _)

/-- Counts stored by the two routines: numerator additions in the accumulating
table, and comparisons/subtractions in the greedy turn matcher. The positive
table-entry scan visits exactly the `2 * classes * edges` allocated slots. -/
theorem compact_matching_work (ps : Counts G) :
    let batch := compactWithCount G (lanes G ps)
    let matched := reports (PhysicalLane.uses G batch.1) (keys G) (compact_balance G ps)
    batch.2 ≤ ps.length * G.nE ∧
      (matched.map fun r => r.2.2).sum ≤ 12 * LaneClass.count n m * G.nE := by
  refine ⟨(coalesce_additions G (lanes G ps)).trans_le (input_lanes_le G ps),?_⟩
  have raw := (reports_size _ (keys G) (keys_nodup G) (compact_balance G ps)).2
  calc
    _ ≤ 6 * (compact G (lanes G ps)).length := by simpa only [PhysicalLane.uses,List.length_map] using raw
    _ ≤ 6 * (LaneClass.count n m * (G.nE*2)) := Nat.mul_le_mul_left _ (compact_size G _)
    _ = _ := by ring

open private key_mem from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueStockLanes
open OptimizedPricing.SparseNewton.Prepared (owner_some)

/-- Given an optimal common-denominator stock on a unit physical graph,
construct the actual four-valent child of size at most
`3V+(20k+8)E`, where `k` is the number of signed terminal coordinates.
The unit capacities, terminal benchmark, and class conservation all follow
from the supplied stock. -/
theorem padded_compact_of_counts (ps : Counts G) (D : ℕ) (pos : 0 < D)
    (euler : InnerEuler G (fun _ => 1)) (opt : Optimal G (fun _ => 1) (interpret D ps)) :
    let H := network G (compactRows G ps)
    let child := FourValent.Pad.graph H
    let cap := FourValent.Pad.cap H
    Island.UnitFour child cap ∧ child.nV + child.nE ≤
      3*G.nV + (20*LaneClass.count n m+8)*G.nE ∧
      ∃ F : Stock child, Optimal child cap F ∧ OnGrid D F ∧ value F = value (interpret D ps) := by
  let xs := compact G (lanes G ps)
  have typed := compact_shape G (lanes G ps)
  have homes (a : Record G) (h : a ∈ xs) : owner G (a.record G).toPort = a.target.2 ∧
      owner G (a.record G).fromPort = a.source.2 :=
    ⟨(congrArg Prod.snd (typed a h).2).symm,(congrArg Prod.snd (typed a h).1).symm⟩
  have located_end (j : Key G) (p : Port G) (wall : owner G p = j.2) :
      LocatedEnd G (keys G) (pin G) j p := by
    cases h : pin G j with
    | none =>
      have hj := (key_mem G j).mpr h
      simpa [LocatedEnd,h,wall] using And.intro hj (ordinary G j hj)
    | some t =>
      have eq := (owner_some G j.2 t).mp h
      simp [LocatedEnd,h,wall,key_mem,eq]
  have capOld (e : Fin G.nE) : loadUnits ps e ≤ D := by
    have cap := opt.1.2 e
    rw [load_interpret,div_le_iff₀ (show 0 < (D : ℝ) by exact_mod_cast pos)] at cap
    exact_mod_cast (show (loadUnits ps e : ℝ) ≤ D by simpa using cap)
  have budget (p : Port G) : laneMass G (PhysicalLane.uses G xs) p ≤ D :=
    (compact_capacity G (lanes G ps) p).trans_le (fits G ps D capOld p)
  have valueOld : value (interpret D ps) ≤
      (∑ c, laneReward G xs Prod.fst (pin G) c (fun t => (LaneClass.score c t : ℝ))) / D := by
    simp only [xs,compact_reward,reward,value_interpret,le_refl]
  obtain ⟨four,stock⟩ := padded_optimal_of_lanes G xs (keys G) (keys_nodup G) Prod.fst (pin G)
    (fun a ha => (show a.target.1 = (dst G (cell G a)).1 from congrArg Prod.fst (typed a ha).2))
    (fun a ha => ⟨located_end _ _ (homes a ha).2,located_end _ _ (homes a ha).1⟩)
    (compact_balance G ps) D pos budget (fun c t => (LaneClass.score c t : ℝ))
    (fun c s t => by dsimp only; exact_mod_cast LaneClass.score_lipschitz c s t)
    Prod.snd homes (ordinary G) euler (interpret D ps) opt valueOld
  refine ⟨four,(padded_size G (compactRows G ps)).trans ?_,stock⟩
  calc
    _ ≤ 3*G.nV + 8*G.nE + 5*(2*(LaneClass.count n m*(G.nE*2))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (compactRows_size G ps)) _
    _ = _ := by ring


private theorem compact_local (ps : Counts G) : Local G (compactRows G ps) := by
  apply reports_local G _ Prod.snd _ (keys G) (compact_balance G ps)
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨s,t⟩ := compact_shape G _ a ha
  exact ⟨(congrArg Prod.snd t).symm,(congrArg Prod.snd s).symm⟩

/-- Read a child solver's integer path numerators on its *own* target grid. -/
def recoverCompact (ps : Counts G)
    (answer : Counts (FourValent.Pad.graph (network G (compactRows G ps)))) : Counts G :=
  let H := network G (compactRows G ps)
  BoundedReduction.copyCounts (fun q => (readPacket G (compactRows G ps) (compact_local G ps) q).val)
    (FourValent.PadRead.counts H answer)

theorem recoverCompact_optimal {K : ℕ} (ps : Counts G) (D : ℕ) (pos : 0 < D)
    (euler : InnerEuler G (fun _ => 1)) (opt : Optimal G (fun _ => 1) (interpret D ps))
    (answer : Counts (FourValent.Pad.graph (network G (compactRows G ps))))
    (best : Optimal _ (FourValent.Pad.cap (network G (compactRows G ps))) (interpret K answer)) :
    let recovered := interpret K (recoverCompact G ps answer)
    Optimal G (fun _ => 1) recovered ∧ value recovered = value (interpret D ps) := by
  let H := network G (compactRows G ps)
  let projected := FourValent.PadRead.counts H answer
  have valid := FourValent.PadRead.optimal H answer best
  have read := project_stock G (compactRows G ps) (compact_local G ps) (interpret K projected) valid.1
  have rwCounts : interpret K (recoverCompact G ps answer) = _ :=
    BoundedReduction.interpret_copyCounts (fun q => (readPacket G (compactRows G ps) (compact_local G ps) q).val) projected
  obtain ⟨ok,down,_⟩ := read
  rw [← rwCounts] at ok down
  obtain ⟨_,_,F,good,_,same⟩ := padded_compact_of_counts G ps D pos euler opt
  have keep : value (interpret K projected) = value (interpret K answer) := by
    rw [value_interpret,value_interpret,FourValent.PadRead.reward_eq]
  have up : value (interpret D ps) ≤ value (interpret K (recoverCompact G ps answer)) :=
    same.symm.le.trans ((best.2 F good.1).trans (keep.symm.le.trans down))
  exact ⟨⟨ok,fun J hJ => (opt.2 J hJ).trans up⟩,le_antisymm (opt.2 _ ok) up⟩

/-- Executable unit-graph adapter for a rational optimum and a recursive
four-valent solver. Input and output denominators may differ. -/
def solveRational {K : ℕ} (rs : List (Route G × ℚ)) (euler : InnerEuler G (fun _ => 1))
    (opt : Optimal G (fun _ => 1) (rs.map fun a => (a.1,(a.2 : ℝ))))
    (solve : BoundedReduction.UnitSolver n m K) :
    {answer : Counts G // Optimal G (fun _ => 1) (interpret K answer) ∧
      value (interpret K answer) = value (rs.map fun a => (a.1,(a.2 : ℝ)))} := by
  let D := GeneratorCore.commonDen rs
  let ps := GeneratorCore.counts rs
  have nn (z : Route G × ℚ) (hz : z ∈ rs) : 0 ≤ z.2 := by
    have h := opt.1.1 (z.1,(z.2 : ℝ)) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    exact_mod_cast (show (0 : ℝ) ≤ z.2 from h)
  have same : interpret D ps = rs.map fun a => (a.1,(a.2 : ℝ)) := GeneratorCore.interpret_counts rs nn
  have init : Optimal G (fun _ => 1) (interpret D ps) := same ▸ opt
  let H := network G (compactRows G ps)
  let a := solve (FourValent.Pad.graph H) (FourValent.Pad.cap H)
    (padded_compact_of_counts G ps D (GeneratorCore.commonDen_pos rs) euler init).1
  obtain ⟨ok,val⟩ := recoverCompact_optimal G ps D (GeneratorCore.commonDen_pos rs) euler init a.val a.property
  exact ⟨recoverCompact G ps a.val,ok,val.trans (congrArg value same)⟩

end Multiflow.DoubleClique.StockLanes
