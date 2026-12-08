import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestrictionIsland
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryFees
import Multiflow.Existence.Reductions.DoubleCliqueNormalizedObstruction
import Multiflow.Existence.InternalEdges.DoubleCliqueForcedShares

/-! Actual all-center and midpoint-pooled local optimal stocks in a pruned
minimum obstruction. All components inherit slack from one original real
optimum; the physical label and the constant site are prescribed. -/
namespace Multiflow.DoubleClique.CutParity.Restriction

open Island Island.PortGeometry

variable {n m p q k : ℕ} {G : Network n m}

def StrictLocalOptimum (c : Fin G.nE → ℕ) (x : Fin G.nV) (ord : Ordinary G x)
    (label : Fin G.nE → Bool → Terminal p q) (s : Site p q) : Prop :=
  let I := zeroComponentIsland G c x ord label
  let J := localNetwork G (zeroComponent G c x) label
  let C := localCap G c (zeroComponent G c x) label
  ∃ H : Stock J, Optimal J C H ∧ value H = I.constantRow s (fun i => (C i : ℝ)) ∧
    ∀ i, I.stub i = none → (J.edge i).1 ≠ (J.edge i).2 → load H i < (C i : ℝ)

theorem obstruction_local_optima (B : NormalizedObstruction n m k) (hk : 0 < k)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (positive : ∀ e, 0 < B.c e)
    (core : ∀ x, Ordinary B.G x → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val x))
    (x : Fin B.G.nV) (ord : Ordinary B.G x) :
    (∀ fallback, (∀ f ∈ minimizers B.G B.c, f.val x = .center) →
      StrictLocalOptimum B.c x ord (centerLabel B.c (zeroComponent B.G B.c x) fallback) .center) ∧
    (∀ f ∈ minimizers B.G B.c, ∀ a d, f.val x = .midpoint a d →
      StrictLocalOptimum B.c x ord (pooledLabel B.c (zeroComponent B.G B.c x) a d)
        (pooledSite B.c x a d)) := by
  classical
  obtain ⟨_,_,F,opt,_,slack⟩ := all_minimizers_price B.c (dual B.G)
  let U := zeroComponent B.G B.c x
  have ordinary (t) : B.G.terminal t ∉ U := fun h => zeroComponent_ordinary B.G B.c h t rfl
  have eu : InnerEuler B.G B.c := by
    intro v hv
    rw [B.normal.2 v hv]
    exact ⟨2,rfl⟩
  have props (e) (hs : pricedSleeve B.c e = true) :
      0 < cutLength B.c e ∧ IsOrdinaryEdge B.G e := by simpa [pricedSleeve,IsOrdinaryEdge,Ordinary] using hs
  have balanced (e) (hs : pricedSleeve B.c e = true) (b : Bool) :
      2 * tagColorLoad F e (fun r => !terminalBlue r.src) b ≤ (B.c e : ℝ) := by
    obtain ⟨pos,edge⟩ := props e hs
    have unit : B.c e = 1 := Nat.le_antisymm (B.normal.1 _) (positive e)
    obtain ⟨left,right⟩ := sleeve_half_of_minimal_counterexample hn hm dual B.c eu e unit edge pos
      (fun f hf => ⟨core _ edge.1 f hf,core _ edge.2 f hf⟩) hk
      (fun red blue i _ => B.smallerMass _ _ (unitFour_corner B.c e unit red blue i B.normal))
      B.bad F opt
    rw [tagColorLoad_not,unit]
    cases b <;> norm_num [left,right]
  have build {p q : ℕ} (label : Fin B.G.nE → Bool → Terminal p q) (s : Site p q)
      (pay : ∀ d z, z ∈ F → 0 < z.2 → ∀ v ∈ routesVisits U ordinary z.1,
        let w := assignment (pricedSleeve B.c) (fun r => !terminalBlue r.src) d z.1
        Pays s (label v.enter (w v.enter)) (label v.leave (w v.leave))) :
      StrictLocalOptimum B.c x ord label s :=
    zeroComponent_stock B.c (dual B.G) x ord label s (pricedSleeve B.c)
      (fun r => !terminalBlue r.src) F opt
      (fun u hu => core u (zeroComponent_ordinary B.G B.c hu)) positive slack
      (fun e hs => (props e hs).1) balanced ordinary pay
  constructor
  · intro fallback center
    apply build
    intro d z hz pos v hv
    exact center_visit_pays B.c (dual B.G) x ordinary core center fallback opt hz pos v hv d
  · intro f hf a d mid
    apply build
    intro i z hz pos v hv
    exact pooled_visit_pays B.c (dual B.G) x ordinary core f hf mid opt hz pos v hv i

end Multiflow.DoubleClique.CutParity.Restriction
