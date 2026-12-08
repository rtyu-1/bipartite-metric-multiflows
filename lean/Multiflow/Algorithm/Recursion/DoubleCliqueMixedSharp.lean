import Multiflow.Algorithm.Recursion.DoubleCliqueMixedSharpRoot
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedDrive

/-! The half-grid path counts and operation field passed to the original
capacity solver come from one measured mixed recursion. -/
namespace Multiflow.DoubleClique.Island.MixedSharp
open AlgorithmArithmeticSparse GeneratorAssembly ForkGridPhase
variable {n m : ℕ}
variable (centers : ∀ {a b : ℕ},3≤a → 3≤b → AlgorithmCorrect.Classified a b)
    (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)

private def measured :=
  start (by omega : 0<n) (by omega : 0<m) c normal fun seed b rank width =>
    drive (@centers) b (b+1) hn hm G c normal seed b rank le_rfl (Nat.lt_succ_self _) width

def solve : Work (Answer G c 2) :=
  let r := (measured (@centers) hn hm G c normal).val
  ⟨⟨r.value.paths,r.value.optimal⟩,r.ops⟩

theorem solve_positive : ∀z∈(solve (@centers) hn hm G c normal).value.val,0<z.2 :=
  (measured (@centers) hn hm G c normal).val.value.positive

theorem solve_work : (solve (@centers) hn hm G c normal).ops≤
    GeneratorUnitRate.unitRate unitCoefficient 4 (GeneratorUnitRate.dimension G) :=
  (measured (@centers) hn hm G c normal).property

end Multiflow.DoubleClique.Island.MixedSharp
