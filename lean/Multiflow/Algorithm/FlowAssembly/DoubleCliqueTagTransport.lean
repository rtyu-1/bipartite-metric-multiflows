import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCut
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCounts
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagRewards

/-! Physical forward transport of a feasible path stock at its actual
one-edge red/blue share. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

/-- At the actual oriented crossing, each tag must be a distinct root
of the same color as the endpoint of its piece. -/
def CompatibleTags (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (b : Bool) (p : Route G) : Prop :=
  ∀ (g : Bool) (before after : PhysicalSteps G),
    p.steps = before ++ (e,gateVertex (G := G) e (!g)) :: after →
    G.WalksTo (G.terminal p.src) before (gateVertex (G := G) e g) →
    G.WalksTo (gateVertex (G := G) e (!g)) after (G.terminal p.dst) →
    dist p.src (tagRoot red blue g b) = 2 ∧ dist (tagRoot red blue (!g) b) p.dst = 2

private theorem count_tags (g b : Bool) (i : Fin 4) :
    ([tagIndex g b,tagIndex (!g) b]).count i ≤
      (if b = decide (i = 1 ∨ i = 3) then 1 else 0) := by
  cases g <;> cases b <;> fin_cases i <;> decide

private theorem dist_le_two (s t : Terminal n m) : dist s t ≤ 2 := by
  cases s <;> cases t <;> simp [dist] <;> split <;> decide

theorem exists_tag_packet (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (isBlue : Route G → Bool) (p : Route G)
    (correct : p.uses e = true → CompatibleTags e red blue (isBlue p) p) :
    ∃ rs : List (Route (tagNetwork e red blue)), TagPacketBounds e red blue isBlue p rs := by
  have nd := edges_nodup _ p.walksTo p.simple
  by_cases used : p.uses e = true
  · obtain ⟨g,a,z,rs,split,front,back,_,_,sub,gain⟩ := tag_cut_used e red blue p used (isBlue p)
    have ids : p.steps.map Prod.fst = a.map Prod.fst ++ e :: z.map Prod.fst := by simp [split]
    obtain ⟨old,tags⟩ := tagCut_counts (a.map Prod.fst) (z.map Prod.fst) e
      (tagIndex g (isBlue p)) (tagIndex (!g) (isBlue p)) (packetEdges rs) sub (ids ▸ nd)
    obtain ⟨left,right⟩ := correct used g a z split front back
    rw [left,right] at gain
    refine ⟨rs,⟨fun j => ?_,fun i => ?_,?_⟩⟩
    · simpa only [packetHits,packetEdges,Route.uses,List.contains_iff_mem,ids] using old j
    · simpa only [packetHits,packetEdges,used,true_and] using
        (tags i).trans (count_tags g (isBlue p) i)
    · change _ ≤ cutReward rs
      simp only [used,if_true]
      exact (Nat.add_le_add_right (dist_le_two p.src p.dst) 2).trans gain
  · obtain ⟨rs,sub,gain⟩ := tag_uncut e red blue p
    have avoid : e ∉ p.steps.map Prod.fst := fun h => used (List.contains_iff_mem.mpr h)
    obtain ⟨old,tags⟩ := tagUncut_counts (p.steps.map Prod.fst) e (packetEdges rs) sub nd avoid
    refine ⟨rs,⟨fun j => ?_,fun i => ?_,?_⟩⟩
    · simpa only [packetHits,packetEdges,Route.uses,List.contains_iff_mem] using old j
    · change (packetEdges rs).count _ ≤ _
      simp [tags i,used]
    · simpa only [used,if_false,Nat.add_zero] using gain

/-- The weighted stock on the tagged graph is constructed from the
original stock, including arbitrarily many records of the same route. -/
theorem reaches_tagged_of_original (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (isBlue : Route G → Bool)
    (F : Stock G) (feas : Feasible G c F) (full : load F e = (c e : ℝ))
    (correct : ∀ z ∈ F, 0 < z.2 → z.1.uses e = true → CompatibleTags e red blue (isBlue z.1) z.1) :
    Reaches (tagNetwork e red blue) (tagCapacity c e (tagColorLoad F e isBlue false)) (value F + 2) := by
  classical
  let packet (p : Route G) : List (Route (tagNetwork e red blue)) :=
    if h : ∃ rs, TagPacketBounds e red blue isBlue p rs then h.choose else []
  apply tagStock_of_packets c e unit red blue isBlue F feas full packet
  intro z hz pos
  have h := exists_tag_packet e red blue isBlue z.1 (correct z hz pos)
  simpa only [packet,dif_pos h] using h.choose_spec

def terminalBlue : Terminal n m → Bool
  | .inl _ => false
  | .inr _ => true

/-- A purely finite site condition, evaluated separately for each physical
orientation. It contains no quantifier over route stocks or tagged flows. -/
def GeodesicTagRule (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (f : Pinned G) : Prop :=
  ∀ (g : Bool) (s t : Terminal n m),
    let u := f.val (gateVertex (G := G) e g)
    let v := f.val (gateVertex (G := G) e (!g))
    siteDist (natural s) u + siteDist u v + siteDist v (natural t) =
      siteDist (natural s) (natural t) →
    dist s (tagRoot red blue g (terminalBlue s)) = 2 ∧
      dist (tagRoot red blue (!g) (terminalBlue s)) t = 2

/-- Positive original paths satisfy the hypothesis of the gate site rule
at their actual crossing, by complementary slackness at a pinned potential. -/
theorem reaches_tagged_of_tight_potential (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (F : Stock G)
    (feas : Feasible G c F) (full : load F e = (c e : ℝ)) (f : Pinned G)
    (tight : value F = pinnedCost c f) (tags : GeodesicTagRule e red blue f) :
    Reaches (tagNetwork e red blue)
      (tagCapacity c e (tagColorLoad F e (fun p => terminalBlue p.src) false)) (value F + 2) := by
  apply reaches_tagged_of_original c e unit red blue _ F feas full
  intro z hz pos _ g before after split front back
  let u := gateVertex (G := G) e g
  let v := gateVertex (G := G) e (!g)
  have middle : G.WalksTo u [(e,v)] v := by
    refine ⟨?_,rfl⟩
    cases g <;> simp [u,v,gateVertex,Network.Joins]
  have h := geodesic_piece_of_positive_route f.val f.property feas tight hz pos
    before [(e,v)] after (by simpa [List.append_assoc,v] using split) front middle back
  exact tags g z.1.src z.1.dst h.2

private theorem tag_at (red : Bool → Fin n) (blue : Bool → Fin m) (b : Bool) (s : Terminal n m) :
    tagRoot red blue b (terminalBlue s) = TagRewards.rewardAt red blue b s := by
  cases s <;> rfl

private theorem reward_symm (s t : Terminal n m) : dist s t = dist t s := by
  cases s <;> cases t <;> simp [dist,eq_comm]

private theorem reverse_interval (a l r t : Site n m)
    (h : siteDist a l + siteDist l r + siteDist r t = siteDist a t) :
    siteDist t r + siteDist r l + siteDist l a = siteDist t a := by
  rw [siteDist_symm t r,siteDist_symm r l,siteDist_symm l a,siteDist_symm t a]
  omega

theorem bank_shape_tag_rule (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (f : Pinned G) (bank : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2)) :
    GeodesicTagRule e red blue f := by
  intro g s t
  dsimp only
  cases g
  · intro h
    obtain ⟨_,first,last⟩ := TagRewards.forward_rewards red blue s t bank h
    have same := TagRewards.same_tag_color red blue s t bank h true
    change dist s (tagRoot red blue false (terminalBlue s)) = 2 ∧
      dist (tagRoot red blue true (terminalBlue s)) t = 2
    simpa only [tag_at,same] using And.intro first last
  · intro h
    have rev := reverse_interval _ _ _ _ h
    obtain ⟨_,first,last⟩ := TagRewards.forward_rewards red blue t s bank rev
    have same := TagRewards.same_tag_color red blue t s bank rev false
    change dist s (tagRoot red blue true (terminalBlue s)) = 2 ∧
      dist (tagRoot red blue false (terminalBlue s)) t = 2
    constructor
    · rw [tag_at,reward_symm]
      exact last
    · rw [tag_at,← same,reward_symm]
      exact first

/-- Canonical owner/nonowner tags on a positive center--midpoint or
midpoint--midpoint sleeve transport the original stock at its actual
red share. There is no assumption on a tagged stock or its routes. -/
theorem reaches_tagged_at_bank (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (F : Stock G)
    (feas : Feasible G c F) (full : load F e = (c e : ℝ)) (f : Pinned G)
    (tight : value F = pinnedCost c f)
    (bank : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2)) :
    Reaches (tagNetwork e red blue)
      (tagCapacity c e (tagColorLoad F e (fun p => terminalBlue p.src) false)) (value F + 2) :=
  reaches_tagged_of_tight_potential c e unit red blue F feas full f tight
    (bank_shape_tag_rule e red blue f bank)

end Multiflow.DoubleClique.Island
