import Multiflow.Algorithm.Certificates.DoubleCliqueCertifiedValue
import Multiflow.Complexity.Registers.DoubleCliqueRewardRegisters
import Multiflow.Results.Fractionality.DoubleCliqueScaling

/-! Compare a path table on its output grid with a minimizing edge label.
The two integers compared after clearing denominators and the partial sums
on both sides have bounds in the original graph, even if the edge label
was found using doubled capacities. -/
namespace Multiflow.DoubleClique.RoundedObjective

open GeneratorAssembly RawPaths Island Island.EdgePriceQuery PathBitSize
variable {p q : ℕ} {G : Network p q}

/-- Exact integer equality together with bounds for reading the two objectives. -/
structure Readout (c : Fin G.nE → ℕ) (k : ℕ) (rows : Counts G) (f : Pinned G) : Prop where
  equal : 2 * rewardUnits rows = k * bill c f
  pathSums : ∀ part, part.Sublist rows →
    let a := rewardUnits part
    a.size ≤ rewardWidth (G := G) c ∧ ((a : ℚ) / k).num.natAbs.size ≤ rewardWidth (G := G) c ∧
      ((a : ℚ) / k).den.size ≤ 3
  edgeSums : ∀ s : Finset (Fin G.nE),
    (∑ e ∈ s, c e * edgeLength f e).size ≤ rewardWidth (G := G) c
  comparison : (2 * rewardUnits rows).size ≤ rewardWidth (G := G) c + 1 ∧
    (k * bill c f).size ≤ rewardWidth (G := G) c + 1

theorem readout (hp : 0 < p) (hq : 0 < q) {c : Fin G.nE → ℕ} {k : ℕ} {rows : Counts G}
    {f : Pinned G} (hk : 0 < k) (small : k ≤ 4) (opt : Optimal G c (interpret k rows))
    (best : f ∈ minimizers G c) : Readout c k rows f := by
  have tight := tight_at_minimizer c (pinned_minmax G hp hq) opt best
  have fee := bill_cast c f
  rw [value_interpret] at tight
  have nonzero : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have weight := (div_eq_iff nonzero).mp tight
  have cross : 2 * rewardUnits rows = k * bill c f := by
    exact_mod_cast (show 2 * (rewardUnits rows : ℝ) = (k : ℝ) * bill c f by rw [weight,fee]; ring)
  have sums := fun (part : Counts G) (h : part.Sublist rows) => reward_registers hk small opt.1 h
  have lim := Nat.size_le.mp (sums rows (List.Sublist.refl _)).1
  have doubleBits : (2 * rewardUnits rows).size ≤ rewardWidth (G := G) c + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    omega
  exact ⟨cross, sums, price_registers c (edgeLength f) (edgeLength_le_four f), doubleBits, cross ▸ doubleBits⟩

/-- Scaling the objective by two preserves every minimizer. This allows the
general solver to read its actual label against the original capacities. -/
theorem minimum_of_doubled {c : Fin G.nE → ℕ} {f : Pinned G}
    (best : f ∈ minimizers G (doubleCapacity (G := G) c)) : f ∈ minimizers G c := by
  have scale (h : Pinned G) : bill (doubleCapacity (G := G) c) h = 2 * bill c h := by
    simp only [bill, doubleCapacity, Finset.mul_sum, Nat.mul_assoc]
  apply (minimum_iff c f).mpr
  intro h
  have bounds := (minimum_iff _ f).mp best h
  rw [scale,scale] at bounds
  omega

end Multiflow.DoubleClique.RoundedObjective
