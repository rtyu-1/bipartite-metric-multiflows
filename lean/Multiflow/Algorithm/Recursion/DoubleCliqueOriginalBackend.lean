import Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
import Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
import Multiflow.Model.TerminalMetrics.DoubleCliquePadding

/-! An executable original-capacity primal/dual backend for every pair of
terminal part sizes. An empty part can be padded with an isolated terminal.
Removing the padding restores the actual original vertex IDs in each raw row. -/
namespace Multiflow.DoubleClique.OriginalBackend
open GeneratorAssembly Island Island.EdgePriceQuery OutputCheck
open private uses from Multiflow.Model.TerminalMetrics.DoubleCliquePadding
variable {n m p q : ℕ} {G : Network n m}

private def projectRecord (vertex : ℕ → ℕ) (r : RawPaths.Record) : RawPaths.Record :=
  {r with src := vertex r.src,dst := vertex r.dst}

private def pull (D : Padding G p q) (vertex : ℕ → ℕ) (a : Answer D.network) : Answer G :=
  ⟨a.doubled,a.pathDen,a.paths.map (projectRecord vertex),a.dualDen,a.lengths⟩

private def pushCounts (D : Padding G p q) (ps : Counts G) : Counts D.network :=
  ps.map fun z => (D.route z.1,z.2)

private theorem counts_surj (D : Padding G p q) (ps : Counts D.network) :
    ∃ rows : Counts G, pushCounts D rows = ps := by
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons z ps ih =>
    obtain ⟨r,eq⟩ := D.route_surjective z.1
    obtain ⟨rows,hr⟩ := ih
    exact ⟨(r,z.2)::rows,congrArg₂ List.cons (Prod.ext eq rfl) hr⟩

private theorem project_render (D : Padding G p q) (vertex : ℕ → ℕ)
    (inverse : ∀ v, vertex (D.vertex v).val = v.val) (ps : Counts G) :
    ((pushCounts D ps).map RawPaths.render).map (projectRecord vertex) = ps.map RawPaths.render := by
  simp only [pushCounts,List.map_map]
  apply List.map_congr_left
  intro z _
  apply RawPaths.Record.ext
  · exact (congrArg (fun j : Fin D.size => vertex j.val) (D.commute z.1.src)).trans (inverse _)
  · exact (congrArg (fun j : Fin D.size => vertex j.val) (D.commute z.1.dst)).trans (inverse _)
  · rfl
  · simp [Function.comp_def,projectRecord,RawPaths.render,Padding.route,Padding.step,List.map_map]

private theorem units_push (D : Padding G p q) (ps : Counts G) :
    (∀ e, RawPaths.loadUnits (pushCounts D ps) e = RawPaths.loadUnits ps e) ∧
      RawPaths.rewardUnits (pushCounts D ps) = RawPaths.rewardUnits ps := by
  simp only [pushCounts,RawPaths.loadUnits,RawPaths.rewardUnits,List.map_map,Function.comp_def]
  exact ⟨fun e => by simp only [uses],by simp only [Padding.route,D.metric]⟩

private theorem parsed_positive {rows : List RawPaths.Record} {ps : Counts G}
    (good : RawPaths.parse G rows = some ps) : ∀ z ∈ ps, 0 < z.2 := by
  induction rows generalizing ps with
  | nil => simp [RawPaths.parse] at good; simp [good]
  | cons row rs ih =>
    cases head : RawPaths.read G row with
    | none => simp [RawPaths.parse,head] at good
    | some z =>
      cases tail : RawPaths.parse G rs with
      | none => simp [RawPaths.parse,head,tail] at good
      | some zs =>
        simp [RawPaths.parse,head,tail] at good
        subst ps
        intro x hx
        rcases List.mem_cons.mp hx with rfl|later
        · have u : z.val.2 = row.units := congrArg RawPaths.Record.units z.property
          rw [u]
          by_cases pos : 0 < row.units
          · exact pos
          · have zero := Nat.eq_zero_of_not_pos pos
            simp [RawPaths.read,zero] at head
        · exact ih tail x later

private theorem admissible_pull (D : Padding G p q) {l : Fin G.nE → ℝ}
    (adm : Admissible D.network l) : Admissible G l := by
  refine ⟨adm.1,fun r => ?_⟩
  have h := adm.2 (D.route r)
  change (dist (D.tag r.src) (D.tag r.dst) : ℝ) ≤ pathLength (G := D.network) l (D.route r) at h
  simpa only [D.metric,pathLength,uses] using h

private theorem pull_ok (D : Padding G p q) (vertex : ℕ → ℕ)
    (inverse : ∀ v, vertex (D.vertex v).val = v.val)
    (c : Fin G.nE → ℕ) (a : Answer D.network) (ok : a.check c = true) :
    (pull D vertex a).check c = true := by
  obtain ⟨valid,doubled⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ps,parsed,_,_,adm,_⟩ := check_primal_dual _ _ _ _ _ _ valid
  obtain ⟨xs,rfl⟩ := counts_surj D ps
  obtain ⟨loads,reward⟩ := units_push D xs
  have positive : ∀ z ∈ xs, 0 < z.2 := fun z hz =>
    parsed_positive parsed (D.route z.1,z.2) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have proj : a.paths.map (projectRecord vertex) = xs.map RawPaths.render := by
    rw [←RawPaths.parse_render _ parsed,project_render D vertex inverse]
  simp only [OutputCheck.check,parsed,Bool.and_eq_true_iff,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨cap,den⟩,eq⟩,_⟩ := valid
  have budget := of_decide_eq_true cap
  have old : RawPaths.checkCapacity c a.pathDen xs = true := by
    apply decide_eq_true
    exact ⟨budget.1,fun e => (loads e) ▸ budget.2 e⟩
  have lengths := checkLengths_complete (G := G) a.dualDen den a.lengths (admissible_pull D adm)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,doubled⟩
  change OutputCheck.check G c a.pathDen (a.paths.map (projectRecord vertex)) a.dualDen a.lengths = true
  rw [proj]
  simp only [OutputCheck.check,RawPaths.parse_of_render xs positive,old,Bool.true_and,
    decide_eq_true_eq,Bool.and_eq_true_iff]
  exact ⟨⟨den,reward ▸ eq⟩,lengths⟩

/-- One original pricing execution supplies both the dual label and the
physical rows. The integer serializer adds its independent work report. -/
def positive (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) : Multiflow.AlgorithmArithmeticCG.Work (Answer G) :=
  let solved := OriginalPrimalPricing.solveReport hn hm c
  let encoded := GramAnswer.certifiedWithWork solved.output.solution solved.label
  ⟨encoded.value,solved.ops+encoded.ops⟩

theorem positive_checked (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) :
    (positive hn hm c).value.check c = true := by
  unfold positive
  dsimp only
  let r := OriginalPrimalPricing.solveReport hn hm c
  exact GramAnswer.certified_check r.output.solution r.label r.output.tight

theorem positive_work (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) :
    (positive hn hm c).ops ≤ (OriginalPrimalPricing.solveReport hn hm c).ops+128*(G.nE+1)^4 :=
  let r := OriginalPrimalPricing.solveReport hn hm c
  Nat.add_le_add_left (GramAnswer.certified_work r.output.solution r.label r.output.size) r.ops

private def two (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) : Answer G :=
  (positive hn hm c).value

private theorem two_ok (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) : (two hn hm c).check c = true :=
  positive_checked hn hm c

private def padded (G : Network n m) (c : Fin G.nE → ℕ) : Answer G :=
  let left := addLeft G
  let sw := swapParts left.network
  let right := addLeft sw.network
  pull left Nat.pred (pull sw id (pull right Nat.pred (two (Nat.zero_lt_succ m) (Nat.zero_lt_succ n) c)))

private theorem padded_ok (G : Network n m) (c : Fin G.nE → ℕ) : (padded G c).check c = true := by
  let left := addLeft G
  let sw := swapParts left.network
  let right := addLeft sw.network
  have result := two_ok (G := right.network) (Nat.zero_lt_succ m) (Nat.zero_lt_succ n) c
  have h₁ := pull_ok right Nat.pred (fun _ => rfl) c _ result
  have h₂ := pull_ok sw id (fun _ => rfl) c _ h₁
  exact pull_ok left Nat.pred (fun _ => rfl) c _ h₂

/-- The usual nonempty case operates on the input graph itself. Empty parts
use two isolated vertices and the same physical edge IDs. -/
def solve (G : Network n m) (c : Fin G.nE → ℕ) : Answer G :=
  if h : 0 < n ∧ 0 < m then two h.1 h.2 c else padded G c

theorem solve_checked (G : Network n m) (c : Fin G.nE → ℕ) : (solve G c).check c = true := by
  unfold solve
  split
  · exact two_ok .. 
  · exact padded_ok G c

end Multiflow.DoubleClique.OriginalBackend
