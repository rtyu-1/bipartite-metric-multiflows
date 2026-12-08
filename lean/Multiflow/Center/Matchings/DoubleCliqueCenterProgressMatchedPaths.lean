import Multiflow.Center.Matchings.DoubleCliqueCenterProgressMatchedSplit

/-! A compatible matching of physical ordinary sites routes one integer
unit per matched pair along its two terminal arms and the matched edge.
The two other ports at every site are unused. -/
namespace Karzanov.DoubleClique.Island.CenterProgress
noncomputable section
open CutParity
open scoped Classical
variable {n m : ℕ} {G : Network n m} {ι : Type} [Fintype ι]

/-- Each row is one actual matched pair. All listed physical edges are
separate, and the two outer positions cover all terminal arms. -/
structure MatchedPaths (G : Network n m) (ι : Type) where
  edge : (ι × Fin 3) ↪ Fin G.nE
  gate : ι → Bool → Fin G.nV
  root : ι → Bool → Terminal n m
  ordinary : ∀ i b, Ordinary G (gate i b)
  left : ∀ i, G.Joins (edge (i,0)) (gate i false) (G.terminal (root i false))
  middle : ∀ i, G.Joins (edge (i,1)) (gate i false) (gate i true)
  right : ∀ i, G.Joins (edge (i,2)) (gate i true) (G.terminal (root i true))
  gates_apart : ∀ i, gate i false ≠ gate i true
  reward : ∀ i, dist (root i false) (root i true) = 2
  covers : ∀ e u t, G.Joins e u (G.terminal t) → ∃ i, edge (i,0) = e ∨ edge (i,2) = e

namespace MatchedPaths
variable (M : MatchedPaths G ι)
private theorem different (i : ι) : M.root i false ≠ M.root i true := by
  intro eq
  have h := M.reward i
  rw [eq] at h
  cases z : M.root i true <;> simp [z,dist] at h

private def route (i : ι) : Route G where
  src := M.root i false
  dst := M.root i true
  distinct := M.different i
  steps := [(M.edge (i,0),M.gate i false),(M.edge (i,1),M.gate i true),
    (M.edge (i,2),G.terminal (M.root i true))]
  walksTo := ⟨(M.left i).symm,M.middle i,M.right i,rfl⟩
  simple := by
    have d := G.terminal_injective.ne (M.different i)
    simp [d, M.gates_apart, M.ordinary i false _, M.ordinary i true _, (M.ordinary i false _).symm, (M.ordinary i true _).symm]
  interior := by
    intro v h
    have x : v = M.gate i false ∨ v = M.gate i true := by simpa using h
    rcases x with rfl|rfl <;> exact M.ordinary i _

/-- The emitted routes carry one unit each. -/
def stock : Stock G := Finset.univ.toList.map fun i => (M.route i,1)

theorem value_stock : value M.stock = (Fintype.card ι : ℝ) * 2 := by
  simp [stock,value,route,M.reward,Finset.sum_map_toList,Function.comp_def]

theorem load_stock (e : Fin G.nE) : load M.stock e = if e ∈ Set.range M.edge then 1 else 0 := by
  classical
  have uses (i : ι) : (M.route i).uses e = true ↔ ∃ j : Fin 3, M.edge (i,j) = e := by
    change [M.edge (i,0),M.edge (i,1),M.edge (i,2)].contains e = true ↔ _
    rw [List.contains_iff_mem]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.exists_fin_succ]
    simp [eq_comm]
  simp only [stock,load,List.map_map,Finset.sum_map_toList,Function.comp_def,uses]
  by_cases used : e ∈ Set.range M.edge
  · obtain ⟨⟨k,j⟩,rfl⟩ := used
    have test (i : ι) : (∃ l : Fin 3, M.edge (i,l) = M.edge (k,j)) ↔ i=k := by
      simp [M.edge.injective.eq_iff]
    simp [test]
  · have no (i : ι) : ¬ ∃ k : Fin 3, M.edge (i,k) = e := by rintro ⟨k,h⟩; exact used ⟨(i,k),h⟩
    simp [no,used]

theorem feasible (c : Fin G.nE → ℕ) (one : ∀ e, c e = 1) : Feasible G c M.stock := by
  refine ⟨?_,?_⟩
  · intro a h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    norm_num
  · intro e
    rw [M.load_stock,one]; split <;> norm_num

private theorem central_price (c : Fin G.nE → ℕ) (one : ∀ e, c e=1) :
    pinnedCost c (SaturatedCenter.pin G) = value M.stock := by
  classical
  let p := SaturatedCenter.pin G
  let fee (e : Fin G.nE) := lengthOf p.val e
  have lengthAt {e : Fin G.nE} {u v} (j : G.Joins e u v) :
      fee e = (siteDist (p.val u) (p.val v) : ℝ)/2 := by
    rcases j with j|j <;> simp [fee,lengthOf,j,siteDist_symm (p.val v) (p.val u)]
  have arm {e : Fin G.nE} {u t} (o : Ordinary G u) (j : G.Joins e u (G.terminal t)) : fee e = 1 := by
    rw [lengthAt j,p.property,SaturatedCenter.pin_ordinary o]
    cases t <;> norm_num [siteDist,natural,leftPrice,rightPrice]
  have mid (i : ι) : fee (M.edge (i,1)) = 0 := by
    rw [lengthAt (M.middle i),SaturatedCenter.pin_ordinary (M.ordinary i false),SaturatedCenter.pin_ordinary (M.ordinary i true)]
    norm_num [siteDist]
  have off (e : Fin G.nE) (notUsed : e ∉ Set.range M.edge) : fee e = 0 := by
    have no {u v} (j : G.Joins e u v) : Ordinary G v := by
      intro t ht
      obtain ⟨i,hi|hi⟩ := M.covers e u t (ht ▸ j)
      · exact notUsed ⟨(i,0),hi⟩
      · exact notUsed ⟨(i,2),hi⟩
    rw [lengthAt (show G.Joins e (G.edge e).1 (G.edge e).2 from .inl rfl),
      SaturatedCenter.pin_ordinary (no (show G.Joins e (G.edge e).2 (G.edge e).1 from .inr rfl)),
      SaturatedCenter.pin_ordinary (no (show G.Joins e (G.edge e).1 (G.edge e).2 from .inl rfl))]
    norm_num [siteDist]
  have sum : (∑ e, fee e) = ∑ i : ι × Fin 3, fee (M.edge i) := by
    rw [← Finset.sum_map]
    apply (Finset.sum_subset (Finset.subset_univ _ ) _).symm
    intro e _ he
    exact off e (fun ⟨i,eq⟩ => he (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩))
  change (∑ e, fee e * (c e : ℝ)) = _
  simp only [one,Nat.cast_one,mul_one,sum,Fintype.sum_prod_type,Fin.sum_univ_three,mid,add_zero,
    arm (M.ordinary _ false) (M.left _),arm (M.ordinary _ true) (M.right _), M.value_stock]
  simp [mul_two]

/-- The path rows are an integral optimum in any unit network with these
matched arms. -/
theorem optimal (c : Fin G.nE → ℕ) (one : ∀ e, c e=1) :
    Optimal G c M.stock ∧ OnGrid 1 M.stock := by
  constructor
  · refine ⟨M.feasible c one,fun H hH => ?_⟩
    rw [← M.central_price c one]
    exact weakDuality (pinned_admissible _ (SaturatedCenter.pin G).property) hH
  · intro a h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact ⟨1,by norm_num⟩

/-- Coupling the matched arm pair at any one of its sites preserves the
optimum. Only the other two physical edge IDs at that site are tested. -/
theorem contradicts_miss {B : Input n m} (M : MatchedPaths B.G ι) {v} (D : FourFork B.G B.c v)
    (dual : PinnedDuality D.network) (off : ∀ b : Bool, D.arm (1,b) ∉ Set.range M.edge) : False := by
  apply B.not_two_unused D dual M.stock (M.feasible B.c B.one)
  · exact (M.central_price B.c B.one).symm.trans B.centerCost
  · intro b; rw [M.load_stock,if_neg (off b)]

end MatchedPaths
end
end Karzanov.DoubleClique.Island.CenterProgress
