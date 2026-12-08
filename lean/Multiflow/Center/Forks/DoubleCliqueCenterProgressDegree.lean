import Multiflow.Center.Forks.DoubleCliqueCenterProgressArms
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSearch
import Multiflow.Existence.Bridges.DoubleCliqueBridgeVertexDeletion

/-! What two failed physical scans imply locally. An ordinary loss-strict
fork has one or two terminal arms unless the bridge scan succeeds. Its
ordinary neighbors remain connected when the fork is removed. -/
namespace Multiflow.DoubleClique.Island.CenterProgress.Input
noncomputable section
open scoped Classical
open CutParity
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} (B : Input n m)
variable {v : Fin B.G.nV} (D : FourFork B.G B.c v)

include D

private theorem ordinary_neighbor (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ i, Ordinary B.G (D.neighbor i) := by
  classical
  by_contra! h
  have atRoot (i : FourPorts) : ∃ t, D.neighbor i = B.G.terminal t := by
    by_contra! empty
    exact h i empty
  choose s hs using atRoot
  have pair (j : Fin 2) : dist (s (j,false)) (s (j,true)) = 2 := by
    let σ := Equiv.prodCongr (Equiv.swap (0 : Fin 2) j) (Equiv.refl Bool)
    apply B.terminal_arm_pair (D.permuted σ)
    · change D.neighbor (Equiv.swap 0 j 0, false) = _
      rw [Equiv.swap_apply_left, hs]
    · change D.neighbor (Equiv.swap 0 j 0, true) = _
      rw [Equiv.swap_apply_left, hs]
  obtain ⟨k,g,S,hk,_,_,_,_,cost⟩ := B.split_certificate D (dual D.network)
  have lab i : D.asRows.portLabel g i = natural (s i) := by
    have eq := D.asRows.replacement_off g .center _ (D.away i)
    change (D.asRows.replacement g .center).val (D.neighbor i) = D.asRows.portLabel g i at eq
    rw [hs, (D.asRows.replacement g .center).property] at eq
    exact eq.symm
  have center_dist (u : Terminal n m) : siteDist .center (natural u) = 2 := by cases u <;> rfl
  have le := (cost .center).1
  simp only [ForkRows.chordCharge,ForkRows.starCharge,lab,natural_distance,pair,center_dist,
    Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] at le
  omega

private theorem ordinary_of_neighbor {i : FourPorts} (ord : Ordinary B.G (D.neighbor i)) :
    IsOrdinaryEdge B.G (D.arm i) := by
  rcases D.joined i with h | h <;> rw [IsOrdinaryEdge, h]
  · exact ⟨D.ordinary,ord⟩
  · exact ⟨ord,D.ordinary⟩

private theorem subcubic (dual : ∀ H : Network n m, PinnedDuality H) :
    (ordinaryEdgesAt B.G v).card ≤ 3 := by
  obtain ⟨i,s,t⟩ := B.terminal_neighbor D dual
  have atRoot := D.joined i
  rw [t] at atRoot
  have sub : ordinaryEdgesAt B.G v ⊆ (Finset.univ.erase i).map D.arm := by
    intro e he
    obtain ⟨ordinary,inc⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨j,rfl⟩ := D.cover e (by rw [B.one]; decide) inc
    have diff : j ≠ i := by
      intro eq
      subst j
      rcases atRoot with h|h
      · exact ordinary.2 s (congrArg Prod.snd h)
      · exact ordinary.1 s (congrArg Prod.fst h)
    exact Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩,rfl⟩
  simpa [Fintype.card_prod] using Finset.card_le_card sub

/-- In a positive unique-center component with no bridge, every site has
two or three ordinary incident edge IDs. In particular this excludes the
singleton case as well, using the split scan itself. -/
theorem degree_of_bridge_miss (dual : ∀ H : Network n m, PinnedDuality H)
    (miss : BridgeSearch.scan B.G = none) :
    2 ≤ (ordinaryEdgesAt B.G v).card ∧ (ordinaryEdgesAt B.G v).card ≤ 3 := by
  refine ⟨?_, B.subcubic D dual⟩
  obtain ⟨i,oi⟩ := B.ordinary_neighbor D dual
  have ei := B.ordinary_of_neighbor D oi
  have member : D.arm i ∈ ordinaryEdgesAt B.G v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ei, incident (D.joined i)⟩
  by_contra! small
  have pos := Finset.card_pos.mpr ⟨D.arm i,member⟩
  have count : (ordinaryEdgesAt B.G v).card = 1 := by omega
  obtain ⟨e,only⟩ := Finset.card_eq_one.mp count
  have matchID : D.arm i = e := Finset.mem_singleton.mp (only ▸ member)
  let side (w : Fin B.G.nV) := decide (w = v)
  apply (BridgeSearch.miss_iff B.G).mp miss
  refine ⟨D.arm i,ei,side,?_,?_⟩
  · rcases D.joined i with eq | eq <;> simp [side,eq,D.away i]
  · intro j different oj
    have both : (B.G.edge j).1 ≠ v ∧ (B.G.edge j).2 ≠ v := by
      have cannot : ¬ ((B.G.edge j).1 = v ∨ (B.G.edge j).2 = v) := by
        intro touch
        have mem : j ∈ ordinaryEdgesAt B.G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,oj,touch⟩
        exact different ((Finset.mem_singleton.mp (only ▸ mem)).trans matchID.symm)
      tauto
    simp [side,both]

theorem connected_after_deletion (dual : ∀ H : Network n m, PinnedDuality H)
    (conn : NoSleeves.Connected B.c) (miss : BridgeSearch.scan B.G = none)
    (x y : Fin B.G.nV) (ox : Ordinary B.G x) (oy : Ordinary B.G y) (xv : x ≠ v) (yv : y ≠ v) :
    ∃ xs : PhysicalSteps B.G, B.G.WalksTo x xs y ∧ ∀ e ∈ xs.map Prod.fst,
      IsOrdinaryEdge B.G e ∧ (B.G.edge e).1 ≠ v ∧ (B.G.edge e).2 ≠ v := by
  obtain ⟨xs,walk,valid⟩ := conn x y ox oy
  apply ordinary_walk_after_deletion _ v x y (B.subcubic D dual) xv yv
    ⟨xs,walk,fun e he => (valid e he).2⟩
  intro e oe side cuts stable
  exact (BridgeSearch.miss_iff B.G).mp miss ⟨e,oe,side,cuts,stable⟩

end
end Multiflow.DoubleClique.Island.CenterProgress.Input
