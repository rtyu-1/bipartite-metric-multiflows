import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
import Multiflow.Center.NeighborLabels.DoubleCliqueMajorityCorner

/-! Rigidity of each individual unit sleeve in a minimum counterexample,
for arbitrary part sizes and the original free multiflow objective. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

/-- Once ordinary labels are reduced to centers and midpoints, an off-half
unit sleeve would give a strictly smaller integer Eulerian instance. Its
grid optimum restores to the original graph with the same denominator. -/
theorem gridOpt_of_off_half_sleeve (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (positive : 0 < cutLength c e)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    {k : ℕ} (hk : 0 < k) (smaller : SmallerCorners c e k)
    (F : Stock G) (opt : Optimal G c F)
    (off : tagColorLoad F e (fun p => terminalBlue p.src) false ≠ 1/2) :
    GridOpt G c k := by
  obtain ⟨f,_,red,blue,b,bank,traffic,tight,expensive,_,S,best,grid,gain,eq⟩ :=
    majority_corner_of_optimum hn hm dual c eu e unit ord positive core k smaller F opt off
  exact CornerPackets.gridOpt_of_corner_stock hk c e unit F opt.1 f tight red blue b
    bank traffic expensive S best.1 grid gain eq

/-- Every real optimum in such an obstruction assigns exactly half of the
unit to each color. The conclusion is per physical edge, including parallel
unit edges. Both original-network color loads are quantified explicitly. -/
theorem sleeve_half_of_minimal_counterexample (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (positive : 0 < cutLength c e)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    {k : ℕ} (hk : 0 < k) (smaller : SmallerCorners c e k)
    (bad : ¬ GridOpt G c k) (F : Stock G) (opt : Optimal G c F) :
    tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
    tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2 := by
  have red : tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 := by
    by_contra off
    exact bad (gridOpt_of_off_half_sleeve hn hm dual c eu e unit ord positive core hk smaller F opt off)
  obtain ⟨f,hf,_,_,price,_⟩ := TagRewards.tags_of_positive_sleeve c hn hm e positive core
  have full := full_of_positive_price (pinned_admissible f.val f.property) opt.1
    (tight_at_minimizer c (dual G) opt hf) price
  have total := tagColorLoad_add F e (fun p => terminalBlue p.src)
  rw [full,unit,Nat.cast_one,red] at total
  exact ⟨red,by linarith⟩

/-- In a unit/degree-four minimum obstruction the set of attainable red
shares is the singleton half profile. Its coordinates are actual ordinary
edges with positive capacity and positive price. The comparison instances
are required to be smaller only within the same normalized graph class. -/
theorem optimal_profiles_eq_singleton (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v))
    {k : ℕ} (hk : 0 < k) (smaller : ∀ (H : Network n m) (d : Fin H.nE → ℕ),
      UnitFour H d → ordinaryMass H d < ordinaryMass G c → GridOpt H d k)
    (bad : ¬ GridOpt G c k) :
    let E := {e : Fin G.nE // IsOrdinaryEdge G e ∧ 0 < cutLength c e ∧ 0 < c e}
    {x : E → ℝ | ∃ F : Stock G, Optimal G c F ∧
      ∀ e : E, tagColorLoad F e.val (fun p => terminalBlue p.src) false = x e} =
      {(fun _ : E => (1/2 : ℝ))} := by
  dsimp only
  let E := {e : Fin G.nE // IsOrdinaryEdge G e ∧ 0 < cutLength c e ∧ 0 < c e}
  have eu : InnerEuler G c := by
    intro v h
    rw [normal.2 v h]
    exact ⟨2,rfl⟩
  have forced (F : Stock G) (opt : Optimal G c F) (e : E) :
      tagColorLoad F e.val (fun p => terminalBlue p.src) false = 1/2 := by
    have unit : c e.val = 1 := Nat.le_antisymm (normal.1 _) e.property.2.2
    exact (sleeve_half_of_minimal_counterexample hn hm dual c eu e.val
      unit e.property.1 e.property.2.1
      (fun f hf => ⟨core f hf _ e.property.1.1,core f hf _ e.property.1.2⟩)
      hk (fun red blue b _ => smaller _ _ (unitFour_corner c e.val unit red blue b normal))
      bad F opt).1
  ext x
  constructor
  · rintro ⟨F,opt,eq⟩
    exact Set.mem_singleton_iff.mpr (funext fun e => (eq e).symm.trans (forced F opt e))
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain ⟨_,_,F,opt,_,_⟩ := all_minimizers_price c (dual G)
    exact ⟨F,opt,forced F opt⟩

end Multiflow.DoubleClique.Island
