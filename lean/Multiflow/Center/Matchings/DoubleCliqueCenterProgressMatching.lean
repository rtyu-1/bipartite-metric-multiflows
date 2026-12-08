import Multiflow.Center.Configuration.DoubleCliqueCenterProgress
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport

/-! The all-active case of a reciprocal single-arm component never requires
Hall's theorem. Its ordinary vertices with a given true-arm color form a
closed set. Moving that set from the center to an opposite-color natural
root preserves every physical edge length. -/
namespace Karzanov.DoubleClique.Island.CenterProgress
noncomputable section
open CutParity
open scoped Classical
variable {n m : ℕ} {G : Network n m}

/-- A nonempty region closed under ordinary edges must have arms of both
colors if the center is the only minimizing pin. Direct terminal edges and
ordinary components elsewhere do not affect the argument. -/
theorem no_monochrome_region (c : Fin G.nE → ℕ)
    (single : minimizers G c = {SaturatedCenter.pin G})
    (region : Fin G.nV → Prop) (inOrd : ∀ v, region v → Ordinary G v)
    (closed : ∀ e u v, G.Joins e u v → region u → Ordinary G v → region v)
    (other : Terminal n m)
    (colors : ∀ e u t, G.Joins e u (G.terminal t) → region u → terminalBlue t ≠ terminalBlue other) :
    ∀ v, ¬ region v := by
  classical
  let p := SaturatedCenter.pin G
  let f : Pinned G := ⟨fun v => if region v then natural other else p.val v, fun t => by
    change (if region (G.terminal t) then _ else _) = _
    rw [if_neg (fun h => inOrd (G.terminal t) h t rfl),p.property]⟩
  have cross {t : Terminal n m} (ht : terminalBlue t ≠ terminalBlue other) :
      siteDist (natural other) (natural t) = siteDist (.center : Site n m) (natural t) := by
    cases other <;> cases t <;> simp_all [terminalBlue,natural,siteDist,leftPrice,rightPrice]
  have eq (e : Fin G.nE) (u v : Fin G.nV) (joins : G.Joins e u v) (hu : region u) :
      siteDist (f.val u) (f.val v) = siteDist (p.val u) (p.val v) := by
    change siteDist (if region u then _ else _) (if region v then _ else _) = _
    rw [if_pos hu, SaturatedCenter.pin_ordinary (inOrd u hu)]
    by_cases hv : Ordinary G v
    · rw [if_pos (closed e u v joins hu hv),SaturatedCenter.pin_ordinary hv]
      cases other <;> simp [natural,siteDist,leftPrice,rightPrice]
    · obtain ⟨t,ht⟩ : ∃ t, v = G.terminal t := by simpa only [Ordinary,not_forall,not_not] using hv
      subst v
      rw [if_neg (fun h => inOrd _ h t rfl), p.property]
      exact cross (colors e u t joins hu)
  have lengths (e : Fin G.nE) : EdgePriceQuery.edgeLength f e = EdgePriceQuery.edgeLength p e := by
    by_cases l : region (G.edge e).1
    · exact eq e _ _ (.inl rfl) l
    by_cases r : region (G.edge e).2
    · exact (siteDist_symm _ _).trans ((eq e _ _ (.inr rfl) r).trans (siteDist_symm _ _))
    · simp [EdgePriceQuery.edgeLength, f,l,r]
  have same : EdgePriceQuery.bill c f = EdgePriceQuery.bill c p := by simp only [EdgePriceQuery.bill,lengths]
  have best : p ∈ minimizers G c := by rw [single]; simp [p]
  have alt := (EdgePriceQuery.minimum_iff c f).2 (fun h => same ▸ (EdgePriceQuery.minimum_iff c p).1 best h)
  rw [single,Finset.mem_singleton] at alt
  intro v hv
  have atVertex := congrArg (fun (g : Pinned G) => g.val v) alt
  change (if region v then natural other else p.val v) = (SaturatedCenter.pin G).val v at atVertex
  rw [if_pos hv,SaturatedCenter.pin_ordinary (inOrd v hv)] at atVertex
  cases other <;> contradiction

/-- Sites whose every ordinary port is active have no edge to a site
with only one active port: the receiver rule at that site would force the
reverse port to be its neighbor's unique active port. On reciprocal active
edges the true-arm colors agree. These two local facts exclude every
all-active site, including on disconnected physical networks. -/
theorem no_all_active (c : Fin G.nE → ℕ) (single : minimizers G c = {SaturatedCenter.pin G})
    (red : Fin n) (blue : Fin m) (allActive : Fin G.nV → Prop) (color : Fin G.nV → Bool)
    (ordinary : ∀ u, allActive u → Ordinary G u)
    (neighbor : ∀ e u v, G.Joins e u v → allActive u → Ordinary G v → allActive v ∧ color u = color v)
    (arm : ∀ e u t, G.Joins e u (G.terminal t) → allActive u → terminalBlue t = color u) :
    ∀ u, ¬ allActive u := by
  intro u hu
  let t : Terminal n m := if color u then .inl red else .inr blue
  apply no_monochrome_region c single (fun v => allActive v ∧ color v = color u)
      (fun v h => ordinary v h.1) (fun e v w join hv ow =>
        let z := neighbor e v w join hv.1 ow; ⟨z.1,z.2.symm.trans hv.2⟩) t _ u ⟨hu,rfl⟩
  intro e v s join hv
  rw [arm e v s join hv.1, hv.2]
  cases h : color u <;> simp [t,h,terminalBlue]

end
end Karzanov.DoubleClique.Island.CenterProgress
