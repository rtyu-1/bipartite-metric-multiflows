import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRecords
import Multiflow.Optimization.Rounding.DoubleCliqueGridEncoding
import Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledCountRead
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongBackendDispatch

/-! Construct integral checker reports on a frozen island. A center with a
tight terminal-degree equation pools the other terminals on that side, solves
the resulting two-pole problem, and reads the same edge IDs back on the
original island. Both the degree search and the returned paths are executable. -/
namespace Multiflow.DoubleClique.Island.Frozen.LocalReports

open GeneratorAssembly
open private pull from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity
open private swap_ceiling from Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
open private incidence flags flags_pay flags_sum incidence_cost distance_bound from Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation

variable {n m p q : ℕ} {G : Network n m}

abbrev Checked (G : Network n m) (c : Fin G.nE → ℕ) := {r : Report G // r.check c = true}

def ofCounts (c : Fin G.nE → ℕ) (ps : Counts G) (opt : Optimal G c (interpret 1 ps)) : Checked G c :=
  let dual := StrongBackendDispatch.certified G c
  ⟨⟨(RawPaths.positiveCounts ps).map RawPaths.render,dual.value.val.dualDen,dual.value.val.lengths⟩,
    RawPaths.check_counts (by decide) ps opt dual.value.val dual.value.property⟩

/-- In particular a midpoint island always has two poles on each side. -/
def small (hn : 0<n) (hm : 0<m) (two : min n m ≤ 2) (c : Fin G.nE → ℕ)
    (eu : InnerEuler G c) : Checked G c :=
  let out := SmallPartCapacity.solveEuler hn hm two StrongBackendDispatch.solve
    StrongBackendDispatch.checked G c eu
  ofCounts c out.val out.property.1

private def liftRows (tag : Terminal n m → Terminal p q)
    (rs : Counts (Pooling.network G tag)) : Counts G :=
  rs.map fun z => ((Pooling.readRoute G tag z.1).val,z.2)

private theorem lift_load (tag : Terminal n m → Terminal p q)
    (rs : Counts (Pooling.network G tag)) (e : Fin G.nE) :
    load (interpret 1 (liftRows tag rs)) e = load (interpret 1 rs) e := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [liftRows,interpret,load,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Pooling.readRoute_uses]

private theorem lift_value (tag : Terminal n m → Terminal p q)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (rs : Counts (Pooling.network G tag)) :
    value (interpret 1 (liftRows tag rs)) = value (interpret 1 rs) := by
  induction rs with
  | nil => rfl
  | cons z zs ih =>
    let s := Pooling.readRoute G tag z.1
    have src := s.property.1
    have dst := s.property.2.1
    have diff : tag s.val.src ≠ tag s.val.dst := by rw [src,dst]; exact z.1.distinct
    have score := metric _ _ diff
    rw [src,dst] at score
    simp only [liftRows,interpret,value,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,←score]

abbrev Saturates (G : Network n m) (c : Fin G.nE → ℕ) :=
  ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F

/-- An edge pays one for each endpoint that is a terminal. -/
def centerPrices (G : Network n m) : Vector Nat G.nE :=
  Vector.ofFn fun e => ∑ t, incidence G (G.terminal t) e

private theorem center_admissible (G : Network n m) :
    Admissible G (fun e => ((centerPrices G)[e.val] : ℝ)/1) := by
  refine ⟨fun e => by positivity,fun r => ?_⟩
  have paid (t : Terminal n m) : (flags r t : ℝ) ≤
      ∑ e, if r.uses e then (incidence G (G.terminal t) e : ℝ) else 0 := by
    exact_mod_cast flags_pay r t
  calc
    (dist r.src r.dst : ℝ) ≤ 2 := by exact_mod_cast distance_bound r.src r.dst
    _ = ∑ t, (flags r t : ℝ) := (flags_sum r).symm
    _ ≤ _ := Finset.sum_le_sum (fun t _ => paid t)
    _ = _ := by
      rw [Finset.sum_comm]
      unfold pathLength
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : r.uses e <;> simp [h,centerPrices]

private theorem center_cost (c : Fin G.nE → Nat) :
    (OutputCheck.numerator G c (fun e => (centerPrices G)[e.val]) : ℝ) = terminalCeiling G c := by
  simp only [OutputCheck.numerator,centerPrices,Vector.getElem_ofFn,Nat.cast_sum,Nat.cast_mul,
    Finset.sum_mul,terminalCeiling]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => incidence_cost c t

/-- A saturated optimum certifies itself with the terminal-incidence
prices, including when the physical graph contains parallel edges or loops. -/
def saturatedReport (c : Fin G.nE → Nat) (ps : Counts G)
    (opt : Optimal G c (interpret 1 ps)) (witness : Saturates G c) : Checked G c := by
  let prices := centerPrices G
  let r : Report G := ⟨(RawPaths.positiveCounts ps).map RawPaths.render,1,fun e => prices[e.val]⟩
  refine ⟨r,?_⟩
  have qopt := RawPaths.positiveCounts_optimal opt
  have top : value (interpret 1 (RawPaths.positiveCounts ps)) = terminalCeiling G c := by
    obtain ⟨F,feas,sat⟩ := witness
    exact le_antisymm (value_le_ceiling qopt.1) (((ceiling_iff_saturated feas).mpr sat) ▸ qopt.2 F feas)
  have cap : RawPaths.checkCapacity c 1 (RawPaths.positiveCounts ps) = true := by
    apply decide_eq_true
    refine ⟨by decide,fun e => ?_⟩
    have he := qopt.1.2 e
    rw [RawPaths.load_interpret] at he
    simpa using (show ((RawPaths.loadUnits (RawPaths.positiveCounts ps) e : ℝ) ≤ c e) by simpa using he)
  have valueEq : RawPaths.rewardUnits (RawPaths.positiveCounts ps) =
      OutputCheck.numerator G c (fun e => prices[e.val]) := by
    rw [RawPaths.value_interpret,←center_cost c] at top
    simpa [prices] using top
  have admissible := OutputCheck.checkLengths_complete (G:=G) 1 (by decide) (fun e => prices[e.val]) (by simpa [prices] using center_admissible G)
  simpa [r,Report.check,OutputCheck.check,RawPaths.parse_positiveCounts,cap,valueEq,prices] using admissible

abbrev Tight {s : Nat} (w : Fin s → Nat) (i : Fin s) := 2*w i = ∑ j, w j

def redMass (G : Network n m) (c : Fin G.nE → ℕ) (i : Fin n) := degree G c (G.terminal (.inl i))
def blueMass (G : Network n m) (c : Fin G.nE → ℕ) (j : Fin m) := degree G c (G.terminal (.inr j))

private theorem separate {c : Fin G.nE → ℕ} {F : Stock G} (valid : Feasible G c F)
    (sat : SaturatedPairing G c F) (a : Fin n) (half : Tight (redMass G c) a)
    (x : Route G × ℝ) (hx : x∈F) (pos : 0<x.2) :
    Pooling.ownerTag a x.1.src ≠ Pooling.ownerTag a x.1.dst := by
  have diff := x.1.distinct
  cases hs : x.1.src with
  | inr i => cases ht : x.1.dst <;> simp_all [Pooling.ownerTag]
  | inl i =>
    cases ht : x.1.dst with
    | inr j => simp [Pooling.ownerTag]
    | inl j =>
      have h := dominant_red_incident valid sat a half x hx pos hs ht
      have ij : i ≠ j := by rintro rfl; exact diff (hs.trans ht.symm)
      simp only [hs,ht,Sum.inl.injEq] at h
      rcases h with rfl | rfl
      · simp [Pooling.ownerTag,Ne.symm ij]
      · simp [Pooling.ownerTag,ij]

private theorem red_opt {c : Fin G.nE → ℕ} (a : Fin n) (half : Tight (redMass G c) a)
    (existsSat : Saturates G c) (rs : Counts (Pooling.network G (Pooling.ownerTag a)))
    (opt : Optimal (Pooling.network G (Pooling.ownerTag a)) c (interpret 1 rs)) : Optimal G c (interpret 1 (liftRows (Pooling.ownerTag a) rs)) := by
  obtain ⟨F,valid,sat⟩ := existsSat
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  obtain ⟨P,nn,loads,score⟩ := Pooling.project_stock tag F valid.1 (fun x hx pos => by
    have ne := separate valid sat a half x hx pos
    exact ⟨ne,Pooling.owner_metric a _ _ ne⟩)
  refine ⟨⟨nonneg_interpret _ _,fun e => (lift_load tag rs e).le.trans (opt.1.2 e)⟩,fun H hH => ?_⟩
  rw [lift_value tag (Pooling.owner_metric a)]
  calc
    value H ≤ terminalCeiling G c := value_le_ceiling hH
    _ = value F := ((ceiling_iff_saturated valid).mpr sat).symm
    _ = value P := score.symm
    _ ≤ _ := opt.2 P ⟨nn,fun e => (loads e).trans (valid.2 e)⟩

private def red (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (sat : Saturates G c) (a : Fin n) (half : Tight (redMass G c) a) : SmallPartCapacity.Output G c 1 :=
  let tag : Terminal n m → Terminal 2 m := Pooling.ownerTag a
  let out := SmallPartCapacity.twoEuler hm StrongBackendDispatch.solve StrongBackendDispatch.checked
    (Pooling.network G tag) c (Pooling.innerEuler G tag c eu)
  let ps := liftRows tag out.val
  ⟨ps,red_opt a half sat out.val out.property.1,grid_interpret 1 (by decide) ps⟩

private def blue (hn : 0<n) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (sat : Saturates G c) (b : Fin m) (half : Tight (blueMass G c) b) : SmallPartCapacity.Output G c 1 := by
  let D := swapParts G
  have swapped : Saturates D.network c := by
    obtain ⟨F,valid,paired⟩ := sat
    have vf := (D.feasible c F).mpr valid
    refine ⟨D.stock F,vf,(ceiling_iff_saturated vf).mp ?_⟩
    rw [D.values,swap_ceiling,(ceiling_iff_saturated valid).mpr paired]
  exact pull D c (by decide) (red (G:=D.network) hn c (D.innerEuler c eu) swapped b half)

/-- Cache all degrees on this side and scan them once against their sum. -/
def findOwner {s : Nat} (w : Fin s → Nat) : Option (Fin s) :=
  let weights := Vector.ofFn w
  let total := ∑ j : Fin s, weights[j.val]
  (List.finRange s).find? fun i => 2*weights[i.val] == total

theorem findOwner_sound {s} {w : Fin s → Nat} {a} (h : findOwner w = some a) : Tight w a := by
  unfold findOwner at h
  simpa [Tight] using List.find?_some h

theorem findOwner_complete {s} {w : Fin s → Nat} (h : ∃ a, Tight w a) : (findOwner w).isSome := by
  obtain ⟨a,tight⟩ := h
  unfold findOwner
  rw [List.find?_isSome]
  exact ⟨a,List.mem_finRange a,by simpa [Tight] using tight⟩

abbrev HasOwner (G : Network n m) (c : Fin G.nE → ℕ) :=
  (∃ a, Tight (redMass G c) a) ∨ (∃ b, Tight (blueMass G c) b)

/-- Determine the tight side and return its first tight terminal. -/
def chooseOwner (c : Fin G.nE → ℕ) (owner : HasOwner G c) :
    {a : Fin n // Tight (redMass G c) a} ⊕ {b : Fin m // Tight (blueMass G c) b} := by
  match hr : findOwner (redMass G c) with
  | some a => exact .inl ⟨a,findOwner_sound hr⟩
  | none =>
    have right := owner.resolve_left (fun h => by simpa [hr] using findOwner_complete h)
    let pick := findOwner (blueMass G c)
    have found : pick.isSome := findOwner_complete right
    exact .inr ⟨pick.get found,findOwner_sound (by exact (Option.some_get found).symm)⟩

/-- Return an accepted integer report for a saturated center. The real
saturation and existence of a tight side are consumed in proofs only. -/
def center (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (sat : Saturates G c) (owner : HasOwner G c) : Checked G c :=
  let out := match chooseOwner c owner with
    | .inl a => red hm c eu sat a.val a.property
    | .inr b => blue hn c eu sat b.val b.property
  saturatedReport c out.val out.property.1 sat

end Multiflow.DoubleClique.Island.Frozen.LocalReports
