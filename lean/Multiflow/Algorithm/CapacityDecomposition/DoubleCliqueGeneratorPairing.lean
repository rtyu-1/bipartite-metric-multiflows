import Multiflow.Optimization.SupportReduction.DoubleCliqueFullLanePairing
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels

/-! Physical bundle endpoints and start positions for one cone generator. -/
namespace Multiflow.DoubleClique.GeneratorChannels

open RawPaths GeneratorAssembly
open private slot residual_interval from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels

variable {n m : ℕ} (G : Network n m)
abbrev Bundle := Fin (LaneClass.count n m * (G.nE*2))
abbrev Site := LaneCount.Port G (LaneClass.count n m)

def fullWidth (D : ℕ) (ps : Counts G) (i : Bundle G) : ℕ :=
  numerator G (ReserveCore.tails D ps) ((slot G).symm i) / D

def incoming (i : Bundle G) : Site G := LaneCount.target G ((slot G).symm i)
def outgoing (i : Bundle G) : Site G := LaneCount.source G ((slot G).symm i)

private theorem site_total (D : ℕ) (ps : Counts G) (f : Axis G → Site G) (x : Site G) :
    FullLanePairing.total (fullWidth G D ps) (fun i => f ((slot G).symm i)) x =
      LaneCount.groupBy f (fun a => LaneCount.whole (flow G D (ReserveCore.tails D ps) a)) x := by
  unfold FullLanePairing.total LaneCount.groupBy
  rw [← (slot G).sum_comp (fun i => if f ((slot G).symm i) = x then fullWidth G D ps i else 0)]
  simp only [fullWidth,Equiv.symm_apply_apply,whole_eq]

/-- The number of unpaired indices *in the executable physical pairing* agrees
with the start count used by the normalized class-flow estimate. -/
theorem full_starts (D : ℕ) (ps : Counts G) (terminal : Fin G.nV → Bool) (x : Site G) :
    FullLanePairing.starts (fullWidth G D ps) (incoming G) (outgoing G) (fun a => terminal a.1) x =
      LaneCount.starts terminal (flow G D (ReserveCore.tails D ps)) x := by
  have into : FullLanePairing.total (fullWidth G D ps) (incoming G) x = _ :=
    site_total G D ps (LaneCount.target G) x
  have fromSite : FullLanePairing.total (fullWidth G D ps) (outgoing G) x = _ :=
    site_total G D ps (LaneCount.source G) x
  simp only [FullLanePairing.starts,LaneCount.starts,into,fromSite]
  split <;> simp

/-- All full-copy tokens of the residual together are bounded by the physical
generator degree/count estimate. This bound concerns the bounded tail and is
independent of the original capacities. -/
theorem full_tokens_le (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2) :
    (∑ i, fullWidth G D ps i) ≤ ∑ e, ReserveCore.core D ps parity e := by
  rw [←(slot G).sum_comp (fullWidth G D ps)]
  change (∑ a : Fin G.nE × Channel n m, fullWidth G D ps (slot G a)) ≤ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro e _
  let cap := ReserveCore.core D ps parity e
  let x (j : Channel n m) := numerator G (ReserveCore.tails D ps) (e,j)
  have fits : (∑ j,x j) ≤ cap*D := by
    have f := (residual_interval G D pos ps parity e).1
    rw [edge_flow,div_le_iff₀ (show 0 < (D : ℚ) by exact_mod_cast pos)] at f
    rw [show (∑ j,x j) = _ from edge_numerators G (ReserveCore.tails D ps) e]
    exact_mod_cast f
  simp only [fullWidth,Equiv.symm_apply_apply]
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun j _ => Nat.div_mul_le_self (x j) D)).trans fits

theorem piece_full_tokens {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    (∑ i, fullWidth G g.den g.paths i) ≤ G.nE*(G.nE+1) := by
  apply (full_tokens_le G _ (GeneratorCore.commonDen_pos _) _ g.parity).trans
  have bound := (g.residual_spec adm).2.2.1
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => bound e)
  simpa [GeneratorCore.Piece.residual,Nat.mul_comm] using total

end Multiflow.DoubleClique.GeneratorChannels
