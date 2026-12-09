import Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
import Multiflow.Algorithm.Certificates.DoubleCliqueSharpGridCertificate
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalSharpPhases
import Multiflow.Algorithm.TightEdges.DoubleCliqueArchivedFrozenLeaf
import Multiflow.Algorithm.Recursion.DoubleCliqueWeightedSpectrumSolver

/-! Use the sparse reduction for two large terminal parts and the specialized
small-part construction for the other arities. A unit-grid existence proof is
used only for termination of the certificate search. -/
namespace Multiflow.DoubleClique.StrongSparseSpectrum
open GeneratorAssembly AlgorithmCorrect SmallPartCapacity WeightedSpectrumSolver Island
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
variable {n m : ℕ}

abbrev HalfCores (n m : ℕ) := ∀ (G : Network n m) (b : Fin G.nE → ℕ), UnitFour G b → GridOpt G b 2

private def leaf (hn : 2≤n) (hm : 2≤m) (half : HalfCores n m) : SharpUnitMethod.Method hn hm 2 :=
  .measured {
    solve := fun H d base data _ =>
      let r := ArchivedFrozenLeaf.finishMeasured hn hm (eulerBound_iff_unitFour.mpr half) base data
      (r.answer,r.frozenOps)
    bound := by
      intro H d base data stop D room
      have size : Frozen.PhysicalBlock.compactScope H ≤ 1200*D := Nat.mul_le_mul_left 1200 room
      have charge := ArchivedFrozenLeaf.finishMeasured_work hn hm (eulerBound_iff_unitFour.mpr half) base data _ size
      exact charge.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show 2*H.nE+1≤2*D+1 by omega))).trans
        (FrozenBatchRate.compact_tariff (by omega : 0<D))) }

/-- Both fast conversion and sparse decomposition use the same physical
certificate on this Eulerian graph. The fallback is evaluated only on a miss. -/
private def largeEuler (hn : 2≤n) (hm : 2≤m) (half : HalfCores n m) (G : Network n m) (c : Fin G.nE → ℕ)
    (eu : InnerEuler G c) : Output G c 2 :=
  (OriginalSharpPhases.run hn hm (by decide : 0<2) (leaf hn hm half) c eu).answer

def eulerWith (hn : 0<n) (hm : 0<m) (half : 3≤n → 3≤m → HalfCores n m) (G : Network n m)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) : Output G c (denominators n m).1 := by
  by_cases small : min n m ≤ 2
  · have den : (denominators n m).1 = 1 := by simp [denominators,small]; split <;> rfl
    rw [den]
    exact SmallPartCapacity.solveEuler hn hm small StrongBackendDispatch.solve StrongBackendDispatch.checked G c eu
  · have a : 3≤n := by omega
    have b : 3≤m := by omega
    have large : ¬ n+m≤3 := by omega
    have den : (denominators n m).1 = 2 := by simp [denominators,small,large]
    let result := largeEuler (by omega) (by omega) (half a b) G c eu
    exact ⟨result.val,by rw [den]; exact result.property⟩

/-- The general branch makes one doubling pass over the physical slots. -/
@[noinline] def doubledTable {G : Network n m} (c : Fin G.nE→ℕ) : Fin G.nE→ℕ :=
  let tab := Vector.ofFn (doubleCapacity (G:=G) c)
  fun i => tab[i.val]

theorem doubledTable_eq {G : Network n m} (c : Fin G.nE→ℕ) :
    doubledTable (G:=G) c=doubleCapacity (G:=G) c := funext fun i => Vector.getElem_ofFn i.isLt

theorem largeEuler_doubled_rows (hn : 2≤n) (hm : 2≤m) (half : HalfCores n m)
    (G : Network n m) (c : Fin G.nE→ℕ) :
    (largeEuler hn hm half G (doubledTable c) ((doubledTable_eq c).symm ▸ innerEuler_doubleCapacity c)).val =
    (largeEuler hn hm half G (doubleCapacity c) (innerEuler_doubleCapacity c)).val := by
  have congrRows {a b : Fin G.nE→ℕ} (eq : a=b) (eu : InnerEuler G a) :
      (largeEuler hn hm half G a eu).val=(largeEuler hn hm half G b (eq ▸ eu)).val := by
    subst b
    rfl
  exact congrRows (doubledTable_eq c) _

def generalWith (hn : 0<n) (hm : 0<m) (half : 3≤n → 3≤m → HalfCores n m) (G : Network n m)
    (c : Fin G.nE → ℕ) : Output G c (denominators n m).2 := by
  by_cases small : min n m ≤ 2
  · have den : (denominators n m).2 = (if n+m≤3 then 1 else 2) := by
      unfold denominators; split <;> simp [*,small]
    rw [den]
    exact SmallPartCapacity.solveGeneral hn hm small StrongBackendDispatch.solve StrongBackendDispatch.checked G c
  · have a : 3≤n := by omega
    have b : 3≤m := by omega
    have large : ¬ n+m≤3 := by omega
    have den : (denominators n m).2 = 4 := by simp [denominators,small,large]
    let result := largeEuler (by omega) (by omega) (half a b) G (doubledTable (G:=G) c) ((doubledTable_eq c).symm ▸ innerEuler_doubleCapacity c)
    exact ⟨result.val,by rw [den]; exact from_doubled 2 (by decide) c result.val (doubledTable_eq c ▸ result.property.1)⟩

private theorem halfOfCenters (centers : LargeCenters) (a : 3≤n) (b : 3≤m) : HalfCores n m :=
  fromClassifiedCenter (by omega) (by omega) StrongBackendDispatch.solve
    StrongBackendDispatch.checked (centers a b)

def euler (hn : 0<n) (hm : 0<m) (centers : LargeCenters) (G : Network n m)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) : Output G c (denominators n m).1 :=
  eulerWith hn hm (halfOfCenters centers) G c eu

def general (hn : 0<n) (hm : 0<m) (centers : LargeCenters) (G : Network n m)
    (c : Fin G.nE → ℕ) : Output G c (denominators n m).2 :=
  generalWith hn hm (halfOfCenters centers) G c

end Multiflow.DoubleClique.StrongSparseSpectrum
