import Multiflow.Center.Forks.DoubleCliqueNaturalForkTurnCycle

/-! Two port tolls covering the combined contribution of three unit splits. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
variable {n m : ℕ}

/-- The tolls may occur on the same port. Distances are in doubled units. -/
def UnitLinkCertificate (s : Terminal n m) (q : Fin 3 → Fin 2 → Site n m) : Prop :=
  ∃ P Q : Fin 4, ∀ i j : Fin 4, i ≠ j → ∀ A B : Terminal n m, A ≠ B →
    dist A s + dist s B = dist A B →
    6 * dist A B ≤ (∑ k : Fin 3, (siteDist (natural A) (q k (pairSide k i)) +
      siteDist (q k (pairSide k j)) (natural B))) +
      (if P = i ∨ P = j then 2 else 0) + (if Q = i ∨ Q = j then 2 else 0)

end Multiflow.DoubleClique.Island.NaturalFork
