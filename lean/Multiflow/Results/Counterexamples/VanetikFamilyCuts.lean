import Multiflow.Results.Counterexamples.VanetikCuts
import Multiflow.Results.Counterexamples.VanetikTerminalNetwork
import Multiflow.Model.TerminalMetrics.DoubleCliquePadding

/-! Isolating cuts on terminal extensions of the seven-edge graph. -/
namespace Multiflow.DoubleClique.Vanetik

variable {n m p q : ℕ} {G : Network n m}

private theorem cut_pull (D : Padding G p q) (c : Fin G.nE → ℕ) (U : Finset (Fin D.size)) :
    CutParity.cut G c (Finset.univ.filter fun v => D.vertex v ∈ U) =
      CutParity.cut D.network c U := by
  unfold CutParity.cut
  apply Finset.sum_congr rfl
  intro i _
  simp [CutParity.stub, Padding.network]

private theorem cut_map (D : Padding G p q) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV)) :
    CutParity.cut D.network c (U.map D.vertex) = CutParity.cut G c U := by
  rw [← cut_pull]
  congr 1
  ext
  simp

/-- Adding isolated terminals leaves the separating-cut minimum of old terminals unchanged. -/
theorem padding_lambda (D : Padding G p q) (c : Fin G.nE → ℕ) (T : Finset (Terminal n m)) :
    lambda D.network c (T.map D.tag) = lambda G c T := by
  classical
  unfold lambda
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨U,h,eq⟩
    refine ⟨Finset.univ.filter (fun v => D.vertex v ∈ U), ?_, (cut_pull D c U).trans eq⟩
    intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← D.commute]
    exact (h (D.tag t)).trans (by simp)
  · rintro ⟨U,h,eq⟩
    refine ⟨U.map D.vertex, ?_, (cut_map D c U).trans eq⟩
    intro t
    change D.site t ∈ U.map D.vertex ↔ t ∈ T.map D.tag
    constructor
    · intro ht
      obtain ⟨v,hv,idV⟩ := Finset.mem_map.mp ht
      obtain ⟨s,rfl⟩ := D.oldSite t v idV.symm
      rw [D.commute] at idV
      have old := h s
      rw [← D.vertex.injective idV] at old
      simpa using old.mp hv
    · intro ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp ht
      rw [D.commute]
      simpa using (h s).mpr hs

private theorem cut_augment {k : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)
    (ends : Fin k → Terminal n m × Terminal n m) (T : Finset (Terminal n m))
    (outside : ∀ i, (ends i).1 ∉ T ∧ (ends i).2 ∉ T)
    (U : Finset (Fin G.nV)) (isolates : Isolates G T U) :
    CutParity.cut (withTerminalEdges G ends) (withUnitCapacity G c k) U = CutParity.cut G c U := by
  unfold CutParity.cut
  change (∑ e : Fin (G.nE+k), CutParity.stub (withTerminalEdges G ends) (withUnitCapacity G c k) U e) = _
  rw [Fin.sum_univ_add]
  have newStubs (i : Fin k) :
      CutParity.stub (withTerminalEdges G ends) (withUnitCapacity G c k) U (i.natAdd G.nE) = 0 := by
    have left : G.terminal (ends i).1 ∉ U := fun h => (outside i).1 ((isolates _).mp h)
    have right : G.terminal (ends i).2 ∉ U := fun h => (outside i).2 ((isolates _).mp h)
    simp [CutParity.stub, left, right]
  simp only [newStubs, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp [CutParity.stub]

/-- A new edge whose two endpoints are outside the isolated terminal set contributes
zero to every admissible shore, so the set of attained capacities stays the same. -/
theorem augment_lambda {k : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)
    (ends : Fin k → Terminal n m × Terminal n m) (T : Finset (Terminal n m))
    (outside : ∀ i, (ends i).1 ∉ T ∧ (ends i).2 ∉ T) :
    lambda (withTerminalEdges G ends) (withUnitCapacity G c k) T = lambda G c T := by
  unfold lambda
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨U, h, eq⟩
    exact ⟨U, h, (cut_augment G c ends T outside U h).symm.trans eq⟩
  · rintro ⟨U, h, eq⟩
    exact ⟨U, h, (cut_augment G c ends T outside U h).trans eq⟩

/-- The three minima of the seven-edge example persist for every padding and
every terminal-edge attachment disjoint from its distinguished pair. -/
theorem extension_three_cuts {k : ℕ} (D : Padding graph p q)
    (ends : Fin k → Terminal p q × Terminal p q)
    (outside : ∀ i, (ends i).1 ∉ ({D.tag a1, D.tag b1} : Finset _) ∧
                    (ends i).2 ∉ ({D.tag a1, D.tag b1} : Finset _)) :
    let H := withTerminalEdges D.network ends
    let c := withUnitCapacity D.network capacity k
    lambda H c {D.tag a1} = 2 ∧ lambda H c {D.tag b1} = 1 ∧ lambda H c {D.tag a1,D.tag b1} = 1 := by
  have transport (T : Finset (Terminal 3 3)) (subset : T ⊆ {a1,b1}) :
      lambda (withTerminalEdges D.network ends) (withUnitCapacity D.network capacity k) (T.map D.tag) =
        lambda graph capacity T := by
    apply (augment_lambda D.network capacity ends (T.map D.tag) ?_).trans (padding_lambda D capacity T)
    intro i
    have inclusion : T.map D.tag ⊆ ({D.tag a1,D.tag b1} : Finset _) := by
      simpa using (Finset.map_subset_map (f := D.tag)).mpr subset
    exact ⟨fun h => (outside i).1 (inclusion h), fun h => (outside i).2 (inclusion h)⟩
  obtain ⟨a,b,ab⟩ := three_cuts
  exact ⟨by simpa using (transport {a1} (by simp)).trans a,
    by simpa using (transport {b1} (by simp)).trans b,
    by simpa using (transport {a1,b1} (by rfl)).trans ab⟩

/-- All newly adjoined edges end at terminals, so ordinary degrees are preserved. -/
theorem augment_innerEuler {k : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)
    (ends : Fin k → Terminal n m × Terminal n m) (old : InnerEuler G c) :
    InnerEuler (withTerminalEdges G ends) (withUnitCapacity G c k) := by
  intro v ordinary
  have off (t : Terminal n m) : G.terminal t ≠ v := (ordinary t).symm
  have eq : degree (withTerminalEdges G ends) (withUnitCapacity G c k) v = degree G c v := by
    unfold degree
    change (∑ e : Fin (G.nE+k),
      ((if ((withTerminalEdges G ends).edge e).1 = v then withUnitCapacity G c k e else 0) +
      (if ((withTerminalEdges G ends).edge e).2 = v then withUnitCapacity G c k e else 0))) = _
    rw [Fin.sum_univ_add]
    simp [off]
  rw [eq]
  exact old v ordinary

/-- Every terminal-to-terminal supply edge joins different cliques of the demand graph. -/
def SupplyDisjoint (G : Network n m) : Prop :=
  ∀ (e : Fin G.nE) (s t : Terminal n m),
    G.Joins e (G.terminal s) (G.terminal t) → dist s t = 1

theorem padding_disjoint (D : Padding G p q) (old : SupplyDisjoint G) : SupplyDisjoint D.network := by
  intro e s t joins
  have recover {x : Terminal p q} {v : Fin G.nV} (eq : D.vertex v = D.site x) :
      ∃ y, x = D.tag y ∧ v = G.terminal y := by
    obtain ⟨y,rfl⟩ := D.oldSite x v eq.symm
    exact ⟨y, rfl, D.vertex.injective (eq.trans (D.commute y))⟩
  rcases joins with forward | backward
  · obtain ⟨u,rfl,hu⟩ := recover (congrArg Prod.fst forward)
    obtain ⟨v,rfl,hv⟩ := recover (congrArg Prod.snd forward)
    rw [D.metric]
    exact old e u v (Or.inl (Prod.ext hu hv))
  · obtain ⟨v,rfl,hv⟩ := recover (congrArg Prod.fst backward)
    obtain ⟨u,rfl,hu⟩ := recover (congrArg Prod.snd backward)
    rw [D.metric]
    exact old e u v (Or.inr (Prod.ext hv hu))

theorem augment_disjoint {k : ℕ} (G : Network n m)
    (ends : Fin k → Terminal n m × Terminal n m) (old : SupplyDisjoint G)
    (cross : ∀ i, dist (ends i).1 (ends i).2 = 1) : SupplyDisjoint (withTerminalEdges G ends) := by
  intro e s t h
  refine Fin.addCases (m := G.nE) (n := k) (motive := fun e =>
    (withTerminalEdges G ends).Joins e (G.terminal s) (G.terminal t) → dist s t = 1) ?_ ?_ e h
  · intro i
    simpa only [Network.Joins, withTerminalEdges_old] using old i s t
  · intro i hi
    rw [Network.Joins,withTerminalEdges_new] at hi
    rcases hi with forward | backward
    · obtain rfl := G.terminal_injective (congrArg Prod.fst forward)
      obtain rfl := G.terminal_injective (congrArg Prod.snd forward)
      exact cross i
    · obtain rfl := G.terminal_injective (congrArg Prod.fst backward)
      obtain rfl := G.terminal_injective (congrArg Prod.snd backward)
      have symm : ∀ (x y : Terminal n m), dist y x = dist x y := by
        intro x y
        cases x <;> cases y <;> simp [dist,eq_comm]
      exact (symm _ _).trans (cross i)

end Multiflow.DoubleClique.Vanetik
