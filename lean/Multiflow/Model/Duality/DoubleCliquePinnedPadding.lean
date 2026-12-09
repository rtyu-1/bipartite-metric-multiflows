import Multiflow.Model.Duality.DoubleCliqueFreeDuality
import Multiflow.Model.TerminalMetrics.DoubleCliquePadding

/-! Pinned finite-potential duality descends when isolated terminals are
removed. Folding labels can shorten dual edges, but the projected stock
has the same value, so real weak duality forces equality in the cost. -/
namespace Multiflow.DoubleClique
open Island

namespace Padding
open private stock_surjective loads from Multiflow.Model.TerminalMetrics.DoubleCliquePadding

variable {n m p q : ℕ} {G : Network n m}

theorem pinnedDuality_of_retraction (D : Padding G p q) (r : Site p q → Site n m)
    (fixes : ∀ t, r (natural (D.tag t)) = natural t)
    (short : ∀ x y, siteDist (r x) (r y) ≤ siteDist x y)
    (dual : PinnedDuality D.network) : PinnedDuality G := by
  intro C nonneg
  obtain ⟨H,f,hn,hc,eq⟩ := dual C nonneg
  obtain ⟨F,rfl⟩ := stock_surjective D H
  let g : Pinned G := ⟨fun v => r (f.val (D.vertex v)), fun t => by
    change r (f.val (D.vertex (G.terminal t))) = natural t
    rw [← D.commute t]
    exact (congrArg r (f.property (D.tag t))).trans (fixes t)⟩
  have nn (z) (hz : z ∈ F) : 0 ≤ z.2 :=
    hn (D.route z.1,z.2) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have cap (e) : load F e ≤ C e := by
    simpa only [loads] using hc e
  have edge (e) : lengthOf (G := G) g.val e ≤ lengthOf (G := D.network) f.val e := by
    unfold lengthOf
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast short (f.val (D.vertex (G.edge e).1)) (f.val (D.vertex (G.edge e).2))
  refine ⟨F,g,nn,cap,(realWeakDuality _ (pinned_admissible g.val g.property) F nn C cap).antisymm ?_⟩
  rw [D.values] at eq
  exact (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (edge e) (nonneg e)).trans_eq eq.symm

end Padding

namespace Island

variable {n m p q : ℕ}

/-- Terminal identifications within either part extend to contractions on
the doubled site metric, including all midpoint-to-midpoint distances. -/
def mapRoots (l : Fin p → Fin n) (r : Fin q → Fin m) : Site p q → Site n m
  | .center => .center
  | .left a => .left (l a)
  | .right b => .right (r b)
  | .midpoint a b => .midpoint (l a) (r b)

theorem mapRoots_short (l : Fin p → Fin n) (r : Fin q → Fin m) (x y : Site p q) :
    siteDist (mapRoots l r x) (mapRoots l r y) ≤ siteDist x y := by
  cases x <;> cases y <;> simp only [mapRoots,siteDist,leftPrice,rightPrice] <;>
    (try split_ifs) <;> simp_all

private def swapRoots : Site m n → Site n m
  | .center => .center
  | .left b => .right b
  | .right a => .left a
  | .midpoint b a => .midpoint a b

private theorem swapRoots_dist (x y : Site m n) :
    siteDist (swapRoots x) (swapRoots y) = siteDist x y := by
  cases x <;> cases y <;> simp [swapRoots,siteDist,leftPrice,rightPrice,and_comm]

theorem pinnedDuality_of_addLeft (G : Network n m) (a : Fin n)
    (dual : PinnedDuality (addLeft G).network) : PinnedDuality G := by
  let l : Fin (n+1) → Fin n := Fin.cases a id
  apply (addLeft G).pinnedDuality_of_retraction (mapRoots l id) _ (mapRoots_short l id) dual
  intro t
  cases t with
  | inl i =>
    change Site.left (Fin.cases a id i.succ) = Site.left i
    simp only [Fin.cases_succ, id_eq]
  | inr j => rfl

theorem pinnedDuality_swap (G : Network n m)
    (dual : PinnedDuality (swapParts G).network) : PinnedDuality G := by
  apply (swapParts G).pinnedDuality_of_retraction swapRoots _ (fun x y => (swapRoots_dist x y).le) dual
  intro t
  cases t <;> rfl

private theorem pinnedDuality_left_mono (ha : 0 < n) (hn : n ≤ p) :
    (∀ H : Network p m, PinnedDuality H) → ∀ G : Network n m, PinnedDuality G := by
  obtain ⟨k,rfl⟩ := Nat.le.dest hn
  clear hn
  induction k with
  | zero => exact id
  | succ k ih =>
    intro dual
    apply ih
    intro G
    exact pinnedDuality_of_addLeft G ⟨0,by omega⟩ (dual _)

/-- Duality on a single pair of part sizes supplies every smaller pair
of nonempty parts, for arbitrary nonnegative real edge capacities. -/
theorem pinnedDuality_mono (hn : 0 < n) (hm : 0 < m) (hp : n ≤ p) (hq : m ≤ q)
    (dual : ∀ H : Network p q, PinnedDuality H) (G : Network n m) : PinnedDuality G := by
  have left := pinnedDuality_left_mono hn hp dual
  have right : ∀ H : Network q n, PinnedDuality H := fun H => pinnedDuality_swap H (left _)
  exact pinnedDuality_swap G (pinnedDuality_left_mono hm hq right _)

end Island
end Multiflow.DoubleClique
