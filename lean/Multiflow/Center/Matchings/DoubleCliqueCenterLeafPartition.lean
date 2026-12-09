import Multiflow.Results.Unweighted.DoubleCliqueColorPartition
import Multiflow.Center.Matchings.DoubleCliqueCenterLeafGates
import Multiflow.Center.Matchings.DoubleCliqueCenterLeafShore

/-! A three-arm leaf forces disjoint physical supports for the two
colors. Saturating each support after doubling its capacities gives a
half-integral optimum of the original network. -/
namespace Multiflow.DoubleClique.Island
open CutParity
open scoped Classical
variable {n m : ℕ} {G : Network n m}

private theorem bank_load (F : Stock G) (mask : Fin G.nE → Bool)
    (nn : ∀ a ∈ F, 0 ≤ a.2)
    (colored : ∀ a ∈ F, 0 < a.2 → ∀ e, a.1.uses e = true → mask e = terminalBlue a.1.src)
    (b : Bool) (e : Fin G.nE) :
    load (Pooling.bank F b) e = if mask e = b then load F e else 0 := by
  induction F with
  | nil => simp [Pooling.bank,load]
  | cons a F ih =>
    have tail := ih (fun p h => nn p (List.mem_cons_of_mem _ h))
      (fun p h => colored p (List.mem_cons_of_mem _ h))
    have start : load (Pooling.bank (a::F) b) e =
        (if terminalBlue a.1.src = b then (if a.1.uses e then a.2 else 0) else 0) +
          load (Pooling.bank F b) e := by
      by_cases h : terminalBlue a.1.src = b <;> simp [Pooling.bank,load,h]
    rw [start,tail]
    by_cases used : a.1.uses e = true
    · by_cases pos : 0 < a.2
      · have eq := colored a List.mem_cons_self pos e used
        by_cases same : mask e = b <;> simp [← eq,same,load,used]
      · have zero := le_antisymm (not_lt.mp pos) (nn a List.mem_cons_self)
        by_cases same : mask e = b <;> simp [zero,same,load]
    · by_cases same : mask e = b <;> simp [used,same,load]

/-- Concentrating one color's arms at a single ordinary site suffices
for half-integrality of any real saturated free-pairing instance. -/
theorem GateForColor.gridOpt {v : Fin G.nV} {k : Bool} (gate : GateForColor G v k)
    (ord : Ordinary G v) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (c : Fin G.nE → ℕ) (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F) :
    GridOpt G c 2 := by
  apply Pooling.half_of_color_partition red blue c F valid sat (mask G v k)
  intro b e
  rw [bank_load F _ valid.1 (fun a ha pos f used => gate.used_color ord a.1 (sat.2 a ha pos) f used)]
  split
  · exact valid.2 e
  · exact le_rfl

/-- A unique-center minimal obstruction has no ordinary leaf with three
physical terminal arms. -/
theorem UniqueCenterFailure.no_three_arm_leaf (B : UniqueCenterFailure n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : Ordinary B.G (D.neighbor (1,true))) : False := by
  have gate := B.gate_of_arms (B.pendant_exterior_color D dual s t u hs ht hu ord)
  obtain ⟨F,valid,sat⟩ := B.saturated
  exact B.bad (gate.gridOpt D.ordinary red blue B.c F valid sat)

end Multiflow.DoubleClique.Island
