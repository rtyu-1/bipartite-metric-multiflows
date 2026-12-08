import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeShoreRead
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery

/-! Exact tightness tests and approximate path witnesses on the actual
singly augmented bridge shore. All costs in this module use the original
flow reward unless the error is explicitly doubled. -/
namespace Multiflow.DoubleClique.Island.BridgeTightAugmentation
open BridgeRepair EdgePriceQuery OptimizedPricing
open private shore_noDirect from Multiflow.Existence.Bridges.DoubleCliqueBridgeTagOptimum
open private weightedLength interchange value_le_weighted weighted_le_cost from Multiflow.Model.Duality.DoubleCliquePrice
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes

variable {n m : ℕ} {G : Network n m}

abbrev Tight (s : Fin G.nE → ℕ) (w : Fin G.nV) (t : Terminal n m) :=
  ∃ f ∈ minimizers G s, f.val w = natural t

/-- A single actual sparse value query on the augmented graph tests the
root against the known unaugmented center bill, without contracting the gate. -/
theorem sparse_test (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (w : Fin G.nV) (t : Terminal n m)
    (center : SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side (side w))) :
    let s := shoreCapacity G c e side (side w)
    BoundedQuery.value (G := child G w t) hn hm (capacity c e side w t) =
      bill s (SaturatedCenter.pin G) ↔ Tight s w t := by
  let s := shoreCapacity G c e side (side w)
  let d := capacity c e side w t
  let p := SaturatedCenter.pin G
  let g := BoundedQuery.labels (G := child G w t) hn hm d
  have best := (mem_minimizers _ _).mp (BoundedQuery.labels_minimize (G := child G w t) hn hm d)
  have low := (mem_minimizers _ _).mp center
  have price (f : Pinned G) : pinnedCost (G := child G w t) d f =
      pinnedCost s f + gateFee (f.val w) t := child_price c e side w t f
  change bill (G := child G w t) d g = bill s p ↔ _
  have same : (bill (G := child G w t) d g = bill s p) ↔
      pinnedCost (G := child G w t) d g = pinnedCost s p := by
    rw [← Nat.cast_inj (R := ℝ),bill_cast,bill_cast]
    constructor <;> intro h <;> linarith
  rw [same,price]
  have gf : 0 ≤ gateFee (g.val w) t := by unfold gateFee; positivity
  constructor
  · intro eq
    have lo : pinnedCost s p ≤ pinnedCost s g := low g
    have zero : gateFee (g.val w) t = 0 := by linarith
    refine ⟨g,(mem_minimizers _ _).mpr (fun f => ?_),?_⟩
    · exact (show pinnedCost s g ≤ pinnedCost s p by linarith).trans (low f)
    · apply (siteDist_eq_zero _ _).mp
      unfold gateFee at zero
      exact_mod_cast (show (siteDist (g.val w) (natural t) : ℝ) = 0 by linarith)
  · rintro ⟨f,hm,root⟩
    have fe : gateFee (f.val w) t = 0 := by simp [gateFee,root,(siteDist_eq_zero _ _).mpr rfl]
    have a := best f
    change pinnedCost (G := child G w t) d g ≤ pinnedCost (G := child G w t) d f at a
    rw [price,price,fe,add_zero] at a
    exact le_antisymm (a.trans ((mem_minimizers _ _).mp hm p))
      (by linarith [show pinnedCost s p ≤ pinnedCost s g from low g])

private abbrev tag {w : Fin G.nV} {t : Terminal n m} : Fin (child G w t).nE :=
  (0 : Fin 1).natAdd G.nE

private def partner {w : Fin G.nV} (t : Terminal n m) (p : Route (child G w t)) :=
  if p.src=t then p.dst else p.src

noncomputable def partnerMass {w : Fin G.nV} (t : Terminal n m) (F : Stock (child G w t))
    (z : Terminal n m) : ℝ :=
  (F.map (fun a => if a.1.uses tag = true ∧ partner t a.1 = z then a.2 else 0)).sum

private theorem gateDetour {H : Network n m} (f : Pinned H) (p : Route H)
    (e : Fin H.nE) (w : Fin H.nV) {t : Terminal n m} (arm : H.Joins e w (H.terminal t))
    (used : p.uses e = true) :
    ((siteDist (natural p.src) (f.val w) + siteDist (f.val w) (natural p.dst) : ℕ) : ℝ)
      ≤ 2 * pathLength (lengthOf f.val) p := by
  obtain ⟨pre,post,i,j,cut,first,edge,last⟩ :=
    factor_used_edge _ p.walksTo (List.contains_iff_mem.mp used)
  have split : p.steps = pre ++ [(e,j)] ++ post := by simpa using cut
  have a := distance_le_siteCost f.val pre first
  have b := distance_le_siteCost f.val [(e,j)] (show H.WalksTo i [(e,j)] j from ⟨edge,rfl⟩)
  have c := distance_le_siteCost f.val post last
  rw [f.property] at a c
  have ti := siteDist_triangle (natural p.src) (f.val i) (f.val j)
  have tj := siteDist_triangle (f.val i) (f.val j) (natural p.dst)
  have eqv : w=i ∨ w=j := by
    rcases arm with h|h <;> rcases edge with l|l <;> simp [h,Prod.ext_iff] at l <;> aesop
  have bound : siteDist (natural p.src) (f.val w) + siteDist (f.val w) (natural p.dst)
      ≤ siteCost f.val p.steps := by
    rw [split,siteCost_append,siteCost_append]
    rcases eqv with rfl|rfl <;> omega
  rw [pathLength_eq_steps,← twice_prices]
  exact_mod_cast bound

private theorem metric_detour (u v z : Terminal n m) (zu : z ≠ u) (zv : z ≠ v)
    (col : z.isLeft = u.isLeft ∨ z.isLeft = v.isLeft) :
    dist u v + 2 ≤ dist u z + dist z v := by
  cases u <;> cases v <;> cases z <;> simp_all [dist,Sum.isLeft,Ne.symm] <;> split_ifs <;> omega

private theorem other_detour {w : Fin G.nV} (t z : Terminal n m) (col : z.isLeft = t.isLeft)
    (ne : z ≠ t) (f : Pinned (child G w t)) (atGate : f.val w = natural z)
    (p : Route (child G w t)) (hit : p.uses tag = true) (miss : partner t p ≠ z) :
    (dist p.src p.dst : ℝ) + 2 ≤ pathLength (lengthOf f.val) p := by
  let H := child G w t
  have arm : H.Joins tag w (H.terminal t) := Or.inl (by simp [tag,child,H])
  have h := gateDetour f p tag w arm hit
  rw [atGate,natural_distance,natural_distance] at h
  have endp := end_of_used_arm p arm hit
  have extra : dist p.src p.dst + 2 ≤ dist p.src z + dist z p.dst := by
    rcases endp with hh|hh
    · have nz : p.dst ≠ z := by simpa [partner,hh.symm] using miss
      exact metric_detour _ _ _ (hh ▸ ne) nz.symm (Or.inl (hh ▸ col))
    · have neq : p.src ≠ t := fun h => p.distinct (h.trans hh)
      have nz : p.src ≠ z := by simpa [partner,neq] using miss
      exact metric_detour _ _ _ nz.symm (hh ▸ ne) (Or.inr (hh ▸ col))
  push_cast at h
  have extra' : (dist p.src p.dst : ℝ) + 2 ≤ dist p.src z + dist z p.dst := by exact_mod_cast extra
  linarith

private theorem mass_bound {w : Fin G.nV} (t z : Terminal n m) (col : z.isLeft = t.isLeft)
    (ne : z ≠ t) (f : Pinned (child G w t)) (root : f.val w = natural z)
    (F : Stock (child G w t)) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    value F + 2*(load F tag - partnerMass t F z) ≤ weightedLength (lengthOf f.val) F := by
  induction F with
  | nil => simp [value,load,partnerMass,weightedLength]
  | cons a F ih =>
    have tail := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
    have wa := nn a List.mem_cons_self
    have length := (pinned_admissible f.val f.property).2 a.1
    have pay := mul_le_mul_of_nonneg_right length wa
    by_cases hit : a.1.uses tag = true <;> by_cases endp : partner t a.1 = z
    all_goals simp only [value,load,weightedLength,partnerMass,List.map_cons,List.sum_cons,hit,endp,
      Bool.false_eq_true,and_true,and_false,if_true,if_false] at tail ⊢
    all_goals first | linarith | skip
    have extra := mul_le_mul_of_nonneg_right (other_detour t z col ne f root a.1 hit endp) wa
    linarith

private theorem edge_deficit {H : Network n m} (f : Pinned H) (d : Fin H.nE → ℕ)
    (F : Stock H) (feas : Feasible H d F) (j : Fin H.nE) :
    lengthOf f.val j * ((d j : ℝ) - load F j) ≤ pinnedCost d f - value F := by
  let l := lengthOf f.val
  have adm := pinned_admissible f.val f.property
  have low := value_le_weighted adm F feas.1
  rw [interchange] at low
  have single := Finset.single_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin H.nE))) => mul_nonneg (adm.1 i) (sub_nonneg.mpr (feas.2 i)))
    (Finset.mem_univ j)
  simp only [mul_sub,Finset.sum_sub_distrib] at single
  unfold pinnedCost dualCost
  linarith

/-- At doubled gap below 2/9, every tight root of the same color receives
more than a third of the new edge's flow when the tested root is nontight. -/
theorem heavy_of_near (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (w : Fin G.nV) (ow : CutParity.Ordinary G w) (t z : Terminal n m)
    (center : SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side (side w)))
    (free : ¬ Tight (shoreCapacity G c e side (side w)) w t)
    (tight : Tight (shoreCapacity G c e side (side w)) w z) (color : z.isLeft=t.isLeft)
    (F : Stock (child G w t)) (feas : Feasible _ (capacity c e side w t) F)
    (ε : ℝ) (small : ε < 2/9)
    (near : 2 * (terminalCeiling G (shoreCapacity G c e side (side w)) + 1 - value F) ≤ ε) :
    1/3 < partnerMass t F z := by
  let s := shoreCapacity G c e side (side w)
  let d := capacity c e side w t
  let p := SaturatedCenter.pin G
  have pc : pinnedCost s p = terminalCeiling G s :=
    NoSleeves.center_cost s (shore_noDirect c nd e side _) p (fun _ => SaturatedCenter.pin_ordinary)
  have fr : gateFee (p.val w) t = 1 := by
    change gateFee ((SaturatedCenter.pin G).val w) t = 1
    rw [SaturatedCenter.pin_ordinary ow]
    cases t <;> norm_num [gateFee,natural,siteDist]
  have pchild : pinnedCost (G := child G w t) d p = terminalCeiling G s + 1 := by
    rw [child_price,pc,fr]
  have deficit := edge_deficit (H := child G w t) p d F feas tag
  have one : lengthOf (G := child G w t) p.val tag = 1 := by
    change (siteDist (p.val ((child G w t).edge tag).1) (p.val ((child G w t).edge tag).2) : ℝ) / 2 = _
    simpa only [child,tag,Fin.addCases_right,p.property] using fr
  have unit : d tag = 1 := by simp [d,capacity,tag]
  rw [one,unit,pchild] at deficit
  obtain ⟨f,optimal,root⟩ := tight
  have ne : z ≠ t := fun h => free ⟨f,optimal,h ▸ root⟩
  have cheap : pinnedCost s f = terminalCeiling G s :=
    ((le_antisymm ((mem_minimizers _ _).mp optimal p) ((mem_minimizers _ _).mp center f))).trans pc
  have far : gateFee (f.val w) t = 2 := by
    rw [root]
    unfold gateFee
    rw [natural_distance]
    cases z <;> cases t <;> simp_all [dist,Sum.isLeft] <;> norm_num
  have b := mass_bound t z color ne f root F feas.1
  have le := weighted_le_cost (pinned_admissible (G := child G w t) f.val f.property) feas
  change weightedLength _ F ≤ pinnedCost (G := child G w t) d f at le
  rw [child_price,cheap,far] at le
  change 2 * (terminalCeiling G s + 1 - value F) ≤ ε at near
  norm_num at deficit
  linarith


end Multiflow.DoubleClique.Island.BridgeTightAugmentation
