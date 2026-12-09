import Multiflow.Center.AdjacentVertices.SectionSevenArms
import Multiflow.Center.Matchings.DoubleCliqueCenterProgressMatchedSplit
import Multiflow.Center.Configuration.DoubleCliqueCenterTerminalCount
import Multiflow.Center.Configuration.DoubleCliquePositiveCenterFromScan

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity

variable {n m : ℕ} {origin : CenterOrigin}

/-- Pair the two terminal arms at every ordinary vertex, sending one unit
between their roots. All ordinary-to-ordinary edges have zero load. -/
theorem CenterCase.sectionSeven_paired_optimum (B : CenterCase n m origin)
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∃ F : Stock B.G, Optimal B.G B.c F ∧ OnGrid 1 F ∧ value F = terminalCeiling B.G B.c ∧
      ∀ e, IsOrdinaryEdge B.G e → load F e = 0 := by
  classical
  let V := {v : Fin B.G.nV // Ordinary B.G v}
  choose D s t hs ht reward unused using fun v : V => B.two_terminal_arms hn hm v.val v.property
  let root (v : V) (b : Bool) := if b then t v else s v
  let edge (z : V × Bool) := (D z.1).arm (0,z.2)
  have joins (v : V) (b : Bool) : B.G.Joins (edge (v,b)) v.val (B.G.terminal (root v b)) := by
    cases b
    · change B.G.Joins ((D v).arm (0,false)) v.val (B.G.terminal (s v))
      rw [← hs v]
      exact (D v).joined (0,false)
    · change B.G.Joins ((D v).arm (0,true)) v.val (B.G.terminal (t v))
      rw [← ht v]
      exact (D v).joined (0,true)
  have inj : Function.Injective edge := by
    rintro ⟨v,b⟩ ⟨w,d⟩ eq
    have other := joins w d
    rw [← eq] at other
    have vw : v = w := Subtype.ext (TerminalArmEdge.unique_site v.property w.property
      (joins v b) other).1
    subst w
    have ports : ((0,b) : Fin 2 × Bool) = (0,d) := (D v).arm.injective eq
    exact congrArg (fun q : Bool => (v,q)) (congrArg Prod.snd ports)
  let arm (z : V × Bool) : {e : Fin B.G.nE // TerminalArmEdge B.G e} :=
    ⟨edge z,z.1.val,root z.1 z.2,z.1.property,joins z.1 z.2⟩
  have allArms : Function.Bijective arm := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
    intro e
    obtain ⟨x,a,ox,j⟩ := e.property
    let v : V := ⟨x,ox⟩
    have touches : (B.G.edge e.val).1 = x ∨ (B.G.edge e.val).2 = x := by
      rcases j with l|r <;> simp [*]
    obtain ⟨⟨k,b⟩, h⟩ := (D v).cover e.val (by rw [B.one]; decide) touches
    have other := (D v).joined (k,b)
    rw [h] at other
    have endpoint : (D v).neighbor (k,b) = B.G.terminal a := by
      rcases other with l|l <;> rcases j with r|r <;>
        obtain ⟨hl,hr⟩ := Prod.mk.inj (l.symm.trans r) <;>
        first | assumption | exact hl.trans hr | exact hr.trans hl
    fin_cases k
    · exact ⟨(v,b),Subtype.ext h⟩
    · exact (unused v b a endpoint).elim
  have ceiling : terminalCeiling B.G B.c = (Fintype.card V : ℝ) * 2 := by
    rw [B.terminal_count]
    have count : Fintype.card {e : Fin B.G.nE // TerminalArmEdge B.G e} =
        Fintype.card V * 2 := by
      simpa [Fintype.card_prod] using (Fintype.card_congr (Equiv.ofBijective arm allArms)).symm
    exact_mod_cast count
  have distinct (v : V) : s v ≠ t v := by
    intro st
    have far := reward v
    rw [st] at far
    cases h : t v <;> simp [h,dist] at far
  let route (v : V) : Route B.G := {
    src := s v
    dst := t v
    distinct := distinct v
    steps := [(edge (v,false),v.val),(edge (v,true),B.G.terminal (t v))]
    walksTo := ⟨(joins v false).symm,joins v true,rfl⟩
    simple := by
      have apart := B.G.terminal_injective.ne (distinct v)
      simp [apart,(v.property (s v)).symm,v.property (t v)]
    interior := by
      intro x hx
      have eq : x = v.val := by simpa using hx
      rw [eq]
      exact v.property }
  let F : Stock B.G := Finset.univ.toList.map fun v : V => (route v,1)
  have uses (v : V) (e : Fin B.G.nE) :
      (route v).uses e = true ↔ ∃ b : Bool, edge (v,b) = e := by
    change [edge (v,false),edge (v,true)].contains e = true ↔ _
    rw [List.contains_iff_mem]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (h|h)
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have loads (e : Fin B.G.nE) : load F e = if e ∈ Set.range edge then 1 else 0 := by
    simp only [F,load,List.map_map,Finset.sum_map_toList,Function.comp_def,uses]
    by_cases hit : e ∈ Set.range edge
    · obtain ⟨⟨v,b⟩,rfl⟩ := hit
      have test (w : V) : (∃ d : Bool, edge (w,d) = edge (v,b)) ↔ w = v := by
        simp [inj.eq_iff]
      simp [test]
      calc
        _ = (if v = v then (1 : ℝ) else 0) := by
          apply Finset.sum_eq_single v
          · intro w _ ne
            exact if_neg ne
          · simp
        _ = 1 := if_pos rfl
    · have off (v : V) : ¬ ∃ b, edge (v,b) = e := by
        rintro ⟨b,eq⟩; exact hit ⟨(v,b),eq⟩
      simp [off,hit]
  have feasible : Feasible B.G B.c F := by
    constructor
    · intro row mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      norm_num
    · intro e
      rw [loads,B.one]; split <;> norm_num
  have top : value F = terminalCeiling B.G B.c := by
    rw [ceiling]
    simp [F,value,route,Finset.sum_map_toList,Function.comp_def,reward]
  refine ⟨F,⟨feasible,fun _ h => (value_le_ceiling h).trans_eq top.symm⟩,?_,top,?_⟩
  · intro row mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨1,by norm_num⟩
  · intro e ordinary
    rw [loads,if_neg]
    rintro ⟨⟨v,b⟩,rfl⟩
    rcases joins v b with h|h <;> rw [IsOrdinaryEdge,h] at ordinary
    · exact ordinary.2 _ rfl
    · exact ordinary.1 _ rfl

/-- Under the all-splits-strict hypothesis, splitting along the two terminal
arms of a physical fork contradicts the value attained by the unit paths. -/
theorem PositiveCenterResidual.sectionSeven_no_rejected_forks (B : PositiveCenterResidual n m)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (v : Fin B.G.nV) (ov : Ordinary B.G v) : False := by
  obtain ⟨D,_,_,_,_,_,ordinary⟩ := B.two_terminal_arms hn hm v ov
  obtain ⟨F,opt,_,top,off⟩ := B.sectionSeven_paired_optimum hn hm
  let P : CenterProgress.Input n m := ⟨B.G,B.c,B.normal,B.one,B.noDirect,B.uniquePin,
    fun {w} E J h => B.rejected w E J h.1⟩
  apply P.not_two_unused D (dual D.network) F opt.1 top
  intro b
  apply off
  rcases D.joined (1,b) with h|h <;> rw [IsOrdinaryEdge,h]
  · exact ⟨ov,ordinary b⟩
  · exact ⟨ordinary b,ov⟩


/-- Section 7. In a normalized bridgeless component with a unique center pin
and at least one ordinary vertex, some physical split retains the optimal
value. The split is chosen independently of the parent optimal stock. -/
theorem exists_value_preserving_split {n m : ℕ} {G : Network n m}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (one : ∀ e, c e = 1) (nd : NoSleeves.NoDirect c) (conn : NoSleeves.Connected c)
    (uniquePin : minimizers G c = {SaturatedCenter.pin G})
    (loops : ∀ v, CutParity.Ordinary G v → ∀ e, 0 < c e → G.edge e ≠ (v,v))
    (bridgeless : ¬ ∃ e, OrdinaryBridge G e) (site : ∃ v, CutParity.Ordinary G v) :
    ∃ (v : Fin G.nV) (D : FourFork G c v) (J : Stock D.network),
      Optimal D.network D.capacity J ∧ ∀ F : Stock G, Optimal G c F → value J = value F := by
  classical
  let dual (H : Network n m) : PinnedDuality H := pinned_minmax H (by omega) (by omega)
  have minPin : SaturatedCenter.pin G ∈ minimizers G c := by rw [uniquePin]; simp
  have parentValue (F : Stock G) (opt : Optimal G c F) : value F = terminalCeiling G c :=
    (tight_at_minimizer c (dual G) opt minPin).trans
      (NoSleeves.center_cost c nd _ (fun _ => SaturatedCenter.pin_ordinary))
  by_contra miss
  have strict {v : Fin G.nV} (D : FourFork G c v) (J : Stock D.network)
      (opt : Optimal D.network D.capacity J) : value J < terminalCeiling G c := by
    have preserved : terminalCeiling D.network D.capacity = terminalCeiling G c := by
      change terminalCeiling D.asRows.network D.asRows.capacity = terminalCeiling G c
      simp only [terminalCeiling, D.asRows.supply_eq]
    apply lt_of_le_of_ne ((value_le_ceiling opt.1).trans_eq preserved)
    intro eq
    exact miss ⟨v, D, J, opt, fun F hF => eq.trans (parentValue F hF).symm⟩
  let P : CenterProgress.Input n m := ⟨G, c, normal, one, nd, uniquePin, strict⟩
  obtain ⟨v, ov⟩ := site
  let B := P.toResidual dual conn loops ((BridgeSearch.miss_iff G).mpr bridgeless) ov
  exact PositiveCenterResidual.sectionSeven_no_rejected_forks B hn hm dual v ov

/-- Every positive residual has an ordinary vertex. If every endpoint were
a terminal, no-directness would zero all capacities, contradicting the
strict degree inequality of any red terminal. -/
private theorem hasOrdinary (hn : 0<n) (B : PositiveCenterResidual n m) :
    ∃ v, CutParity.Ordinary B.G v := by
  classical
  by_contra absent
  have endpoint (v : Fin B.G.nV) : ∃ t, v=B.G.terminal t := by
    by_contra! no
    exact absent ⟨v,no⟩
  have zero (e : Fin B.G.nE) : B.c e=0 := by
    obtain ⟨s,hs⟩ := endpoint (B.G.edge e).1
    obtain ⟨t,ht⟩ := endpoint (B.G.edge e).2
    exact B.noDirect e s t (.inl (Prod.ext hs ht))
  have deg (v : Fin B.G.nV) : degree B.G B.c v = 0 := by simp [degree,zero]
  have strict := B.strictRed ⟨0,hn⟩
  simp only [deg, Nat.mul_zero, Finset.sum_const_zero, Nat.lt_irrefl] at strict

open private three_positive from Multiflow.Center.Configuration.DoubleCliqueCenterObstruction

/-- Strict terminal balance forces three labels in each nonempty part of a
positive residual. Section 7 therefore also applies when a caller only knows
that the input terminal parts are nonempty. -/
theorem PositiveCenterResidual.impossible_of_nonempty_parts (B : PositiveCenterResidual n m)
    (hn : 0 < n) (hm : 0 < m) : False := by
  classical
  have arity {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) (strict : ∀ i, 2 * a i < ∑ j, a j) :
      3 ≤ r := by
    simpa using (three_positive hr a strict).trans (Finset.card_le_univ _)
  obtain ⟨v,ov⟩ := hasOrdinary hn B
  exact B.sectionSeven_no_rejected_forks (arity hn _ B.strictRed) (arity hm _ B.strictBlue)
    (fun H => pinned_minmax H hn hm) v ov

end
end Multiflow.DoubleClique.Island
