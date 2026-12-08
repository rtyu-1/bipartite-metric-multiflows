import Multiflow.Center.Configuration.DoubleCliqueArmedCenter
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyArms

/-! The ordinary support of a unique-center obstruction is a simple
subcubic graph. Each ordinary vertex has at least one true terminal arm;
all the terminal arms at a fixed vertex end at distinct same-color roots. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem CenterCase.at_vertex (dual : ∀ H : Network n m, PinnedDuality H)
    (t : Terminal n m) (v : Fin B.G.nV) (ord : CutParity.Ordinary B.G v) : Nonempty (FourFork B.G B.c v) := by
  classical
  have noLoop := B.loopScan (by decide) dual t v ord
  haveI : IsEmpty (LoopReduction.loops B.c v) := ⟨fun a => noLoop a.val a.property.1 a.property.2⟩
  have deg := LoopReduction.degree_decompose B.c v B.normal.1
  have zero : Fintype.card (LoopReduction.loops B.c v) = 0 := Fintype.card_eq_zero
  rw [B.normal.2 v ord,zero,Nat.mul_zero,Nat.add_zero] at deg
  have eq : LoopReduction.effective B.c v = B.c := by
    funext e
    simp [LoopReduction.effective,noLoop e (by rw [B.one]; decide)]
  have R := LoopReduction.rows B.c v (r := 2) (by omega) B.normal.1 ord t
  rw [eq] at R
  exact ⟨⟨R.ordinary,R.arm,R.neighbor,R.live,R.away,R.joined,R.cover⟩⟩

def ordinaryEdgesAt (G : Network n m) (v : Fin G.nV) : Finset (Fin G.nE) :=
  Finset.univ.filter (fun e => IsOrdinaryEdge G e ∧ ((G.edge e).1 = v ∨ (G.edge e).2 = v))

/-- The subcubic degree counts physical edges, so parallel edge copies
cannot be hidden by counting distinct neighbors. -/
theorem CenterCase.subcubic_at (dual : ∀ H : Network n m, PinnedDuality H)
    (t : Terminal n m) (v : Fin B.G.nV) (ord : CutParity.Ordinary B.G v) :
    (∃ e s, B.G.Joins e v (B.G.terminal s)) ∧
      (ordinaryEdgesAt B.G v).card ≤ 3 ∧ ¬ ParallelAt B.G B.c v ∧
      ∀ e, B.G.edge e ≠ (v,v) := by
  classical
  obtain ⟨D⟩ := B.at_vertex dual t v ord
  obtain ⟨i,s,terminal⟩ := B.terminal_neighbor D dual
  have atRoot := D.joined i
  rw [terminal] at atRoot
  have noLoop := B.loopScan (by decide) dual t v ord
  refine ⟨⟨D.arm i,s,atRoot⟩,?_,B.parallelScan (by decide) dual v ord noLoop,
    fun e => noLoop e (by rw [B.one]; decide)⟩
  have sub : ordinaryEdgesAt B.G v ⊆ (Finset.univ.erase i).map D.arm := by
    intro e he
    obtain ⟨ordinary,incident⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨j,rfl⟩ := D.cover e (by rw [B.one]; decide) incident
    have diff : j ≠ i := by
      intro eq
      subst j
      rcases atRoot with h|h
      · exact ordinary.2 s (congrArg Prod.snd h)
      · exact ordinary.1 s (congrArg Prod.fst h)
    exact Finset.mem_map.mpr ⟨j,Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩,rfl⟩
  have h := Finset.card_le_card sub
  simpa [Fintype.card_prod] using h

end
end Multiflow.DoubleClique.Island
