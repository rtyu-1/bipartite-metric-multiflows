import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBlocks

/-! Materializing the same checked rows with different operation counts
preserves all physical sewing data. The extra cost is the sum in catalog order. -/
namespace Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
open AlgorithmArithmeticSparse CutParity
variable {n m : ℕ}

theorem collectWithSetup_fee (B : Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (catalog : Catalog B fallback)
    (old marked : (U : Component B.G B.c) → Work
      {r : Report (catalog.get U).graph // r.check (catalog.get U).caps=true} × ℕ)
    (nd : NoSleeves.NoDirect B.c) (fee : Component B.G B.c → ℕ)
    (delta : ∀ U, (marked U).1.value=(old U).1.value ∧
      (marked U).1.ops=(old U).1.ops+fee U ∧ (marked U).2=(old U).2) :
    let a := collectWithSetup B hn hm fallback catalog old nd
    let b := collectWithSetup B hn hm fallback catalog marked nd
    b.1.value=a.1.value ∧ b.1.ops=a.1.ops+∑ i,fee (catalog.index.equiv i) ∧ b.2=a.2 := by
  have change : marked = fun U => (⟨(old U).1.value,(old U).1.ops+fee U⟩,(old U).2) := by
    funext U
    obtain ⟨value,ops,setup⟩ := delta U
    exact Prod.ext (by cases e : (marked U).1; simp_all) setup
  rw [change]
  simp only [collectWithSetup,Vector.getElem_ofFn,Fin.eta,Finset.sum_add_distrib,true_and,and_self]

end Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
