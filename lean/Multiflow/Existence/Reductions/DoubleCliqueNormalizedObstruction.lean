import Multiflow.Existence.Splitting.DoubleCliqueFourValent
import Multiflow.Algorithm.TightEdges.DoubleCliquePrunedEdges

/-! Existence of a minimum normalized obstruction for the free metric theorem.
The secondary order counts ordinary vertices. With fixed terminal labels this
is equivalent to counting all vertices, including after a physical deletion. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
variable {n m k : ℕ}

theorem eulerBound_iff_unitFour : EulerBound n m k ↔
    ∀ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c → GridOpt G c k := by
  constructor
  · intro bound G c normal
    apply bound
    intro v hv
    rw [normal.2 v hv]
    exact ⟨2,rfl⟩
  · intro bound
    apply UnitExpansion.eulerBound_of_all_one
    intro G he
    obtain ⟨H,d,normal,down⟩ := FourValent.normalize G he
    exact down k (bound H d normal)

/-- Distinct true terminals account for exactly n+m vertices. -/
def ordinaryCount (G : Network n m) : ℕ :=
  Fintype.card {v : Fin G.nV // ∀ t, v ≠ G.terminal t}

theorem vertex_count (G : Network n m) : G.nV = ordinaryCount G + (n+m) := by
  classical
  let emb : Terminal n m ↪ Fin G.nV := ⟨G.terminal,G.terminal_injective⟩
  let E : {v : Fin G.nV // ∀ t, v ≠ G.terminal t} ≃ {v : Fin G.nV // v ∉ Set.range emb} :=
    Equiv.subtypeEquivRight fun v => by simp [Set.mem_range,emb,ne_comm]
  have hsize := Fintype.card_range emb
  have inc : n+m ≤ G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  unfold ordinaryCount
  rw [Fintype.card_congr E,Fintype.card_subtype_compl]
  simp only [Fintype.card_fin,Fintype.card_range,Fintype.card_sum] at *
  omega

/-- A genuine grid obstruction and its full lexicographic induction hypothesis. -/
structure NormalizedObstruction (n m k : ℕ) where
  G : Network n m
  c : Fin G.nE → ℕ
  normal : UnitFour G c
  bad : ¬GridOpt G c k
  smaller : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
    (ordinaryMass H d < ordinaryMass G c ∨
      (ordinaryMass H d = ordinaryMass G c ∧ H.nV < G.nV)) → GridOpt H d k

theorem NormalizedObstruction.smallerMass (B : NormalizedObstruction n m k)
    (H : Network n m) (d : Fin H.nE → ℕ) (normal : UnitFour H d)
    (lt : ordinaryMass H d < ordinaryMass B.G B.c) : GridOpt H d k :=
  B.smaller H d normal (Or.inl lt)

theorem NormalizedObstruction.smallerOrdinary (B : NormalizedObstruction n m k)
    (H : Network n m) (d : Fin H.nE → ℕ) (normal : UnitFour H d)
    (eq : ordinaryMass H d = ordinaryMass B.G B.c) (lt : ordinaryCount H < ordinaryCount B.G) :
    GridOpt H d k :=
  B.smaller H d normal (Or.inr ⟨eq,by rw [vertex_count H,vertex_count B.G]; omega⟩)

/-- First minimize ordinary capacity, then the number of ordinary vertices among
the witnesses of least capacity. Neither step imposes a bound on graph size. -/
theorem normalized_obstruction_of_failure (fail : ¬ EulerBound n m k) :
    Nonempty (NormalizedObstruction n m k) := by
  classical
  have existsBad : ∃ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c ∧ ¬ GridOpt G c k := by
    by_contra none
    apply fail
    apply eulerBound_iff_unitFour.mpr
    intro H d h
    by_contra bad
    exact none ⟨H,d,h,bad⟩
  let P (s : ℕ) := ∃ (G : Network n m) (c : Fin G.nE → ℕ),
    UnitFour G c ∧ ¬ GridOpt G c k ∧ ordinaryMass G c = s
  have someMass : ∃ s, P s := by
    obtain ⟨G,c,h,bad⟩ := existsBad
    exact ⟨_,G,c,h,bad,rfl⟩
  let Q (s : ℕ) := ∃ (G : Network n m) (c : Fin G.nE → ℕ),
    UnitFour G c ∧ ¬ GridOpt G c k ∧ ordinaryMass G c = Nat.find someMass ∧ G.nV = s
  have someSize : ∃ s, Q s := by
    obtain ⟨G,c,h,bad,mass⟩ := Nat.find_spec someMass
    exact ⟨_,G,c,h,bad,mass,rfl⟩
  obtain ⟨G,c,h,bad,mass,size⟩ := Nat.find_spec someSize
  refine ⟨⟨G,c,h,bad,?_⟩⟩
  intro H d hd less
  by_contra other
  have minMass := Nat.find_min' someMass (show P (ordinaryMass H d) from ⟨H,d,hd,other,rfl⟩)
  rcases less with lt|⟨eq,lt⟩
  · omega
  · have minSize := Nat.find_min' someSize (show Q H.nV from ⟨H,d,hd,other,eq.trans mass,rfl⟩)
    omega

end
end Multiflow.DoubleClique.Island

