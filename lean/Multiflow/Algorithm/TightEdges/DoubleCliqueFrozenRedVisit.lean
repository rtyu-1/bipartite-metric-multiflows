import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRounding

/-! Every ordinary component of a connected frozen instance with a nonempty
sleeve cut is visited by positive routes of each color in every optimum.
The visits are entries of the physical walk partition used in local pricing. -/
namespace Multiflow.DoubleClique.Island.Frozen
open CutParity CutParity.Restriction
variable {n m : ℕ} (B : Instance n m)

/-- The same fixed optimal stock supplies both colors in every component. -/
theorem colorVisit (hn : 0<n) (hm : 0<m) (connected : Connected B) (nonempty : B.cut≠[])
    (U : Component B.G B.c) (ordinary : ∀t,B.G.terminal t∉U.val) (F : Stock B.G) (opt : Optimal B.G B.c F)
    (color : Bool) : ∃ (r : Route B.G) (w : ℝ), (r,w)∈F ∧ 0<w ∧ dist r.src r.dst=2 ∧
      terminalBlue r.src=color ∧ ∃ v : Visit B.G U.val,v∈routesVisits U.val ordinary r := by
  obtain ⟨j,marked⟩ := List.exists_mem_of_ne_nil B.cut nonempty
  obtain ⟨ord,_,price⟩ := (B.frozen.1 j).mp marked
  obtain ⟨e,eo,ep,live,hit⟩ := sleeve_on_each_component connected j ord price U
  have half := B.frozen.2.1 F opt e ((B.frozen.1 e).mpr ⟨eo,live,ep⟩)
  have traffic : 0<tagColorLoad F e (fun r => terminalBlue r.src) color := by
    cases color <;> first | rw [half.1]; norm_num | rw [half.2]; norm_num
  obtain ⟨⟨r,w⟩,member,pos,used,hue⟩ := (tagColorLoad_pos_iff F opt.1.1 e _ color).mp traffic
  have same := (minimizing_sleeve_full_same_color B.c (pinned_minmax B.G hn hm) (IsOrdinaryEdge B.G)
    (fun f min i h => ⟨B.core f min _ h.1,B.core f min _ h.2⟩) opt eo ep).2 r w member pos used
  have inSteps : e∈r.steps.map Prod.fst := List.contains_iff_mem.mp used
  obtain ⟨s,mem,eq⟩ := List.mem_map.mp inSteps
  have visible : Restriction.visible B.G U.val s.1=true := by simpa [Restriction.visible,eq] using hit
  have inVisits : s∈(routesVisits U.val ordinary r).flatMap Visit.steps := by
    rw [visits_edges]
    exact List.mem_filter.mpr ⟨mem,visible⟩
  obtain ⟨v,actual,_⟩ := List.mem_flatMap.mp inVisits
  exact ⟨r,w,member,pos,same,hue,v,actual⟩

theorem redVisit (hn : 0<n) (hm : 0<m) (connected : Connected B) (nonempty : B.cut≠[])
    (v : Fin B.G.nV) (ord : Ordinary B.G v) (ordinary : ∀t,B.G.terminal t∉zeroComponent B.G B.c v) :
    ∃ (F : Stock B.G),Optimal B.G B.c F ∧ ∃ (r : Route B.G) (w : ℝ),(r,w)∈F ∧ 0<w ∧ dist r.src r.dst=2 ∧
      terminalBlue r.src=false ∧ ∃ z : Visit B.G (zeroComponent B.G B.c v),z∈routesVisits _ ordinary r := by
  obtain ⟨F,opt,_,_⟩ := B.frozen.2.2
  exact ⟨F,opt,colorVisit B hn hm connected nonempty ⟨_,v,ord,rfl⟩ ordinary F opt false⟩

end Multiflow.DoubleClique.Island.Frozen
