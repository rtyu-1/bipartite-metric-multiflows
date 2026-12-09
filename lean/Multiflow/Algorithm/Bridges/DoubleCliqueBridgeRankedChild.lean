import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeChildTerminals

/-! Restrict terminal arities before a ranked recursive call. The callback
gets the same strict parent rank without assuming a closed grid theorem. -/
namespace Multiflow.DoubleClique.Island.BridgeChildTerminals
open AlgorithmArithmeticSparse GeneratorAssembly ForkGridPhase
variable {n m k : ℕ} {G : Network n m}

theorem ordinary_mass (T : ActiveTerminals.View G) (c : Fin G.nE→ℕ) :
    ordinaryMass T.graph c=ordinaryMass G c := by
  classical
  unfold ordinaryMass
  apply Finset.sum_congr rfl
  intro j _
  have a := congrArg Prod.fst (T.edges j)
  have b := congrArg Prod.snd (T.edges j)
  change T.vertex (T.graph.edge j).1=(G.edge j).1 at a
  change T.vertex (T.graph.edge j).2=(G.edge j).2 at b
  have same : IsOrdinaryEdge T.graph j ↔ IsOrdinaryEdge G j := by
    change (CutParity.Ordinary T.graph _ ∧ CutParity.Ordinary T.graph _) ↔ _
    simp only [IsOrdinaryEdge,T.ordinary,a,b]
    rfl
  rw [same]

def below (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (one : ∀ j,c j=1) (bound : ℕ) (smaller : ordinaryMass G c<bound)
    (solve : ∀ {a b : ℕ},2≤a → 2≤b → (H : Network a b) → (d : Fin H.nE→ℕ) →
      UnitFour H d → (∀ j,d j=1) → ordinaryMass H d<bound → Work (Answer H d k)) :
    Work (Answer G c k) := by
  let prep := ActiveTerminals.prepare G 2 2
  let T := prep.value
  have dims := ActiveTerminals.part_bounds G 2 2
  have lower : 2≤T.red ∧ 2≤T.blue := by simpa only [Nat.min_eq_left hn,Nat.min_eq_left hm] using dims
  let out := solve lower.1 lower.2 T.graph c (T.normal c normal) one ((ordinary_mass T c).trans_lt smaller)
  let ps := out.value.val
  exact ⟨T.recover c out.value,prep.ops+out.ops+3*ps.length+2*(ps.map fun z => z.1.steps.length).sum⟩

end Multiflow.DoubleClique.Island.BridgeChildTerminals
