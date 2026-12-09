import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Trimming an approximately feasible path table to the physical capacities.
All comparisons and subtractions are on nonnegative numerators over one
positive denominator. The algorithm visits the supplied routes without
enumerating unit copies or searching for new routes. -/
namespace Multiflow.DoubleClique.CapacityTrim
open RawPaths GeneratorAssembly
variable {n m : ℕ} {G : Network n m}

/-- Scan the path rows once, allocating the available capacity of one edge.
Rows missing the edge keep their original multiplicity. -/
def atEdge (e : Fin G.nE) : (rows : Counts G) → ℕ → Counts G
  | [], _ => []
  | (p,w)::ps, b =>
    if p.uses e then (p,min w b) :: atEdge e ps (b-w)
    else (p,w) :: atEdge e ps b

private theorem edge_load (e : Fin G.nE) (ps : Counts G) (b : ℕ) :
    loadUnits (atEdge e ps b) e = min (loadUnits ps e) b := by
  induction ps generalizing b with
  | nil => simp [atEdge,loadUnits]
  | cons z ps ih =>
    obtain ⟨p,w⟩ := z
    cases h : p.uses e <;>
      simp only [atEdge,h,if_true,Bool.false_eq_true,if_false,loadUnits,List.map_cons,List.sum_cons] at ih ⊢ <;>
      rw [ih] <;> by_cases hw : w ≤ b <;> simp [Nat.min_def] <;> split_ifs <;> omega

private theorem edge_mono (e f : Fin G.nE) (ps : Counts G) (b : ℕ) :
    loadUnits (atEdge e ps b) f ≤ loadUnits ps f := by
  induction ps generalizing b with
  | nil => rfl
  | cons z ps ih =>
    obtain ⟨p,w⟩ := z
    cases h : p.uses e <;> cases j : p.uses f <;>
      simp only [atEdge,h,j,if_true,Bool.false_eq_true,if_false,loadUnits,List.map_cons,List.sum_cons,
        zero_add] at ih ⊢ <;> first | exact ih _ | exact Nat.add_le_add (Nat.min_le_left ..) (ih _) |
        exact Nat.add_le_add_left (ih _) _

private theorem edge_reward (e : Fin G.nE) (ps : Counts G) (b : ℕ) :
    rewardUnits ps ≤ rewardUnits (atEdge e ps b) + 2*(loadUnits ps e-b) := by
  induction ps generalizing b with
  | nil => simp [rewardUnits,loadUnits,atEdge]
  | cons z ps ih =>
    obtain ⟨p,w⟩ := z
    have two : dist p.src p.dst ≤ 2 := by cases p.src <;> cases p.dst <;> simp [dist] <;> split <;> decide
    cases use : p.uses e with
    | false =>
      simpa only [rewardUnits,atEdge,use,Bool.false_eq_true,if_false,loadUnits,List.map_cons,List.sum_cons,
        zero_add, Nat.add_assoc] using Nat.add_le_add_left (ih b) (dist p.src p.dst*w)
    | true =>
      have smaller := ih (b-w)
      have unit := Nat.mul_le_mul_right (w-min w b) two
      have decomp : dist p.src p.dst*w =
          dist p.src p.dst * min w b + dist p.src p.dst*(w-min w b) := by
        rw [← Nat.mul_add]; congr 1; omega
      change dist p.src p.dst*w + rewardUnits ps ≤ _
      simp only [atEdge,use,if_true]
      have loadHead : loadUnits ((p,w)::ps) e = w + loadUnits ps e := by simp [loadUnits,use]
      rw [loadHead]
      change _ ≤ dist p.src p.dst*min w b + rewardUnits (atEdge e ps (b-w)) + 2*((w+loadUnits ps e)-b)
      omega

private theorem edge_paths (e : Fin G.nE) (ps : Counts G) (b : ℕ) :
    (atEdge e ps b).map Prod.fst = ps.map Prod.fst := by
  induction ps generalizing b with
  | nil => rfl
  | cons z ps ih => rcases z with ⟨p,w⟩; cases h : p.uses e <;> simp [atEdge,h,ih]

private def sweep (b : Fin G.nE → ℕ) : List (Fin G.nE) → Counts G → Counts G
  | [], ps => ps
  | e::es, ps => sweep b es (atEdge e ps (b e))

private theorem sweep_bounds (b : Fin G.nE → ℕ) (es : List (Fin G.nE)) (ps : Counts G) :
    (∀ f, loadUnits (sweep b es ps) f ≤ loadUnits ps f) ∧
    (∀ f ∈ es, loadUnits (sweep b es ps) f ≤ b f) ∧
    (sweep b es ps).map Prod.fst = ps.map Prod.fst ∧
    rewardUnits ps ≤ rewardUnits (sweep b es ps) +
      2*(es.map fun e => loadUnits ps e-b e).sum := by
  induction es generalizing ps with
  | nil => simp [sweep]
  | cons e es ih =>
    let next := atEdge e ps (b e)
    obtain ⟨mono,fit,paths,price⟩ := ih next
    have sub (f : Fin G.nE) := edge_mono e f ps (b e)
    refine ⟨fun f => (mono f).trans (sub f), ?_, paths.trans (edge_paths e ps _), ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|tail
      · exact (mono _).trans ((edge_load _ _ _).le.trans (Nat.min_le_right ..))
      · exact fit f tail
    · have one := edge_reward e ps (b e)
      have suffix : (es.map (fun f => loadUnits next f - b f)).sum ≤
          (es.map (fun f => loadUnits ps f - b f)).sum :=
        List.sum_le_sum (fun f _ => Nat.sub_le_sub_right (sub f) _)
      change rewardUnits ps ≤ rewardUnits (sweep b es next) +
        2*((loadUnits ps e-b e) + (es.map (fun f => loadUnits ps f-b f)).sum)
      change _ ≤ rewardUnits next + _ at one
      omega

/-- Zero rows are removed after the last scan. This keeps the result directly
serializable by the original physical-path certificate parser. -/
def trim (budget : Fin G.nE → ℕ) (ps : Counts G) : Counts G :=
  (sweep budget (List.finRange _) ps).filter (fun z => decide (0 < z.2))

private theorem filter_pay (p : Route G → ℕ → ℕ) (zero : ∀ r, p r 0 = 0) (ps : Counts G) :
    ((ps.filter (fun z => decide (0 < z.2))).map (fun z => p z.1 z.2)).sum =
      (ps.map (fun z => p z.1 z.2)).sum := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    rcases z with ⟨r,w⟩
    cases w <;> simp [zero, ih]

theorem trim_units (budget : Fin G.nE → ℕ) (ps : Counts G) :
    let out := trim budget ps
    (∀ e, loadUnits out e ≤ budget e) ∧
    (out.map Prod.fst).Sublist (ps.map Prod.fst) ∧
    (∀ z ∈ out, 0 < z.2) ∧
    rewardUnits ps ≤ rewardUnits out + 2*∑ e, (loadUnits ps e-budget e) := by
  obtain ⟨_,fit,paths,gain⟩ := sweep_bounds budget (List.finRange _) ps
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    have h := filter_pay (fun r w => if r.uses e then w else 0) (by simp) (sweep budget (List.finRange _) ps)
    exact h.le.trans (fit e (List.mem_finRange _))
  · rw [← paths]
    exact (List.filter_sublist (l:=sweep budget (List.finRange _) ps)).map Prod.fst
  · intro z hz
    exact of_decide_eq_true (List.mem_filter.mp hz).2
  · have h := filter_pay (fun r w => dist r.src r.dst*w) (by simp) (sweep budget (List.finRange _) ps)
    change rewardUnits (trim budget ps) = rewardUnits (sweep budget (List.finRange _) ps) at h
    rw [h,Fin.sum_univ_def]
    exact gain

/-- The rational path table at the original common denominator, with all
physical capacity constraints enforced and reward loss at most twice the
sum of the supplied per-edge overload bounds. Zero capacities are allowed. -/
theorem trim_rational (c : Fin G.nE → ℕ) (den : ℕ) (positive : 0 < den) (ps : Counts G)
    (u : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ u e)
    (overload : ∀ e, load (interpret den ps) e ≤ (c e : ℝ) + u e) :
    let out := trim (fun e => den*c e) ps
    Feasible G c (interpret den out) ∧ OnGrid den (interpret den out) ∧
    out.length ≤ ps.length ∧ value (interpret den ps) ≤ value (interpret den out) + 2*∑ e, (u e : ℝ) := by
  let out := trim (fun e => den*c e) ps
  obtain ⟨fit,paths,_,reward⟩ := trim_units (fun e => den*c e) ps
  have check : checkCapacity c den out = true := decide_eq_true ⟨positive,fit⟩
  obtain ⟨feasible,grid⟩ := checkCapacity_sound c den out check
  refine ⟨feasible,grid, by simpa only [List.length_map] using paths.length_le,?_⟩
  have hd : (0:ℝ) < den := by exact_mod_cast positive
  have each (e : Fin G.nE) : ((loadUnits ps e - den*c e : ℕ) : ℝ) ≤ (u e : ℝ)*den := by
    by_cases cap : den*c e ≤ loadUnits ps e
    · have h := overload e
      rw [load_interpret, div_le_iff₀ hd] at h
      rw [Nat.cast_sub cap, Nat.cast_mul]
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
      exact mul_nonneg (by exact_mod_cast nn e) hd.le
  have ub := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => each e)
  rw [← Finset.sum_mul] at ub
  change rewardUnits ps ≤ rewardUnits out + _ at reward
  have scaled : (rewardUnits ps : ℝ) ≤ rewardUnits out +
      2*∑ e, ((loadUnits ps e - den*c e : ℕ) : ℝ) := by exact_mod_cast reward
  rw [value_interpret,value_interpret]
  change (rewardUnits ps : ℝ) / den ≤ rewardUnits out / den + _
  apply (div_le_iff₀ hd).mpr
  rw [add_mul,div_mul_cancel₀ _ hd.ne']
  linarith

/-- An instrumented version of the same scan. Charge one equality comparison
per inspected physical edge ID and two numerator operations (minimum and
subtraction) when the route uses the target edge. -/
private def probe (e : Fin G.nE) : List (Fin G.nE × Fin G.nV) → Bool × ℕ
  | [] => (false,0)
  | z :: zs =>
    if z.1 = e then (true,1) else
      let (hit,ops) := probe e zs
      (hit,ops+1)

private theorem probe_spec (e : Fin G.nE) (xs : List (Fin G.nE × Fin G.nV)) :
    (probe e xs).1 = (xs.map Prod.fst).contains e ∧ (probe e xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [probe]
  | cons z xs ih =>
    by_cases same : z.1 = e <;> simp [probe,same,ih.1,List.contains_cons,beq_iff_eq]; omega

private def countedEdge (e : Fin G.nE) : Counts G → ℕ → Counts G × ℕ
  | [], _ => ([],0)
  | (p,w)::ps,b =>
    let result := probe e p.steps
    if result.1 then
      let tail := countedEdge e ps (b-w)
      ((p,min w b)::tail.1,result.2+2+tail.2)
    else
      let tail := countedEdge e ps b
      ((p,w)::tail.1,result.2+tail.2)

private def span (ps : Counts G) : ℕ := (ps.map fun z => z.1.steps.length).sum + 2*ps.length

private theorem counted_edge_spec (e : Fin G.nE) (ps : Counts G) (b : ℕ) :
    (countedEdge e ps b).1 = atEdge e ps b ∧ (countedEdge e ps b).2 ≤ span ps := by
  induction ps generalizing b with
  | nil => simp [countedEdge,atEdge,span]
  | cons z ps ih =>
    obtain ⟨p,w⟩ := z
    obtain ⟨eq,le⟩ := probe_spec e p.steps
    change (probe e p.steps).1 = p.uses e at eq
    have one := ih (b-w)
    have two := ih b
    cases h : p.uses e <;>
      simp only [countedEdge,eq,h,Bool.false_eq_true,if_false,if_true,atEdge,one.1,two.1,true_and] <;>
      simp only [span,List.map_cons,List.sum_cons,List.length_cons] at one two ⊢ <;> omega

private def countedSweep (b : Fin G.nE → ℕ) : List (Fin G.nE) → Counts G → Counts G × ℕ
  | [], ps => (ps,0)
  | e::es, ps =>
    let head := countedEdge e ps (b e)
    let tail := countedSweep b es head.1
    (tail.1, head.2+tail.2)

private theorem counted_sweep_spec (b : Fin G.nE → ℕ) (es : List (Fin G.nE)) (ps : Counts G) :
    (countedSweep b es ps).1 = sweep b es ps ∧
      (countedSweep b es ps).2 ≤ es.length * span ps := by
  induction es generalizing ps with
  | nil => simp [countedSweep,sweep]
  | cons e es ih =>
    obtain ⟨head, headCost⟩ := counted_edge_spec e ps (b e)
    obtain ⟨tail,tailCost⟩ := ih (atEdge e ps (b e))
    have paths := edge_paths e ps (b e)
    have same : span (atEdge e ps (b e)) = span ps := by
      have len := congrArg List.length paths
      have steps := congrArg (fun xs => (xs.map fun r : Route G => r.steps.length).sum) paths
      simpa only [span,List.map_map,Function.comp_apply,List.length_map] using
        congrArg₂ (fun a b => a+2*b) steps len
    rw [same] at tailCost
    simp only [countedSweep,head,sweep,tail,true_and,List.length_cons,Nat.succ_mul]
    omega

/-- The counter includes the last positivity test on each row. Zero rows can
contain long paths, so they are included in the input length bound. -/
def trimCounted (budget : Fin G.nE → ℕ) (ps : Counts G) : Counts G × ℕ :=
  let pass := countedSweep budget (List.finRange _) ps
  (pass.1.filter (fun z => decide (0 < z.2)), pass.2+pass.1.length)

theorem trim_counted (budget : Fin G.nE → ℕ) (ps : Counts G) :
    (trimCounted budget ps).1 = trim budget ps ∧
    (trimCounted budget ps).2 ≤
      G.nE * ((ps.map fun z => z.1.steps.length).sum + 2*ps.length) + ps.length := by
  obtain ⟨same,cost⟩ := counted_sweep_spec budget (List.finRange _) ps
  have rows := (sweep_bounds budget (List.finRange _) ps).2.2.1
  have len := congrArg List.length rows
  simp only [List.length_map] at len
  simp only [trimCounted,trim,same,len,true_and]
  simpa only [List.length_finRange,span] using Nat.add_le_add_right cost ps.length

end Multiflow.DoubleClique.CapacityTrim
