import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryReal
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalShares

/-! Exact real marginals of reconstructed stock ends for the two colors of
each original sleeve, retaining the factor two of the doubled local graph. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open private copyOf shareCap_eval from Multiflow.Existence.Reassembly.DoubleCliquePhysicalShares
variable {n m p q p' q' : ℕ} {G : Network n m} {U V : Finset (Fin G.nV)}
  {label : Fin G.nE → Bool → Terminal p q} {label' : Fin G.nE → Bool → Terminal p' q'}

private theorem stub_of_arm (a : Arm G U) :
    physicalStub G U label (copyId G a.key) = some (label a.edge a.bit) := by
  rcases a.joins with h|h <;>
    simp [physicalStub,copyId,Arm.key,h,a.gate.property,a.exterior]

private theorem share_of_arm (c : Fin G.nE → ℕ) (sleeve : Fin G.nE → Bool)
    (x : Fin G.nE → ℝ) (a : Arm G U) (marked : sleeve a.edge = true) :
    shareCap G c U label sleeve x (copyId G a.key) =
      2 * (c a.edge : ℝ) * (if a.bit then x a.edge else 1-x a.edge) := by
  have inside : (G.edge a.edge).1 ∈ U ∨ (G.edge a.edge).2 ∈ U := by
    rcases a.joins with h|h <;> simp [h,a.gate.property]
  rw [shareCap_eval]
  cases hb : a.bit <;> simp [copyOf,copyId,Arm.key,localCap,inside,marked,hb]

/-- Equality of pooled root loads, together with capacity feasibility,
forces equality on every physical copy attached to that root. -/
theorem stockEnd_share (c : Fin G.nE → ℕ) (sleeve : Fin G.nE → Bool) (x : Fin G.nE → ℝ)
    (F : Stock (localNetwork G U label)) (a : Arm G U) (marked : sleeve a.edge = true)
    (cap : ∀ k, load F k ≤ shareCap G c U label sleeve x k)
    (pooled : ∀ t, ∑ k ∈ Finset.univ.filter (fun k => physicalStub G U label k = some t), load F k =
      ∑ k ∈ Finset.univ.filter (fun k => physicalStub G U label k = some t), shareCap G c U label sleeve x k) :
    ∑ i : StockEnd F a.key, i.mass =
      2 * (c a.edge : ℝ) * (if a.bit then x a.edge else 1 - x a.edge) := by
  classical
  have boundary : ¬ ((G.edge a.edge).1 ∈ U ∧ (G.edge a.edge).2 ∈ U) := by
    rcases a.joins with h|h <;> simp [h,a.exterior]
  rw [stockEnd_sum F a.key boundary,← share_of_arm (label := label) c sleeve x a marked]
  exact (Finset.sum_eq_sum_iff_of_le (fun k _ => cap k)).mp (pooled (label a.edge a.bit))
    _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,stub_of_arm a⟩)

/-- Match the two saturated ends of the same physical sleeve with their
original (undoubled) weights. The total transported share is exactly the
prescribed red coordinate or its blue complement. -/
theorem coupled_share (c : Fin G.nE → ℕ) (sleeve : Fin G.nE → Bool) (x : Fin G.nE → ℝ)
    (F : Stock (localNetwork G U label)) (H : Stock (localNetwork G V label'))
    (nonnegF : ∀ a ∈ F, 0 ≤ a.2) (nonnegH : ∀ a ∈ H, 0 ≤ a.2)
    (a : Arm G U) (b : Arm G V) (separate : Disjoint U V) (same : a.key = b.key)
    (marked : sleeve a.edge = true)
    (capF : ∀ k, load F k ≤ shareCap G c U label sleeve x k)
    (capH : ∀ k, load H k ≤ shareCap G c V label' sleeve x k)
    (fullF : ∀ t, ∑ k ∈ Finset.univ.filter (fun k => physicalStub G U label k = some t), load F k =
      ∑ k ∈ Finset.univ.filter (fun k => physicalStub G U label k = some t), shareCap G c U label sleeve x k)
    (fullH : ∀ t, ∑ k ∈ Finset.univ.filter (fun k => physicalStub G V label' k = some t), load H k =
      ∑ k ∈ Finset.univ.filter (fun k => physicalStub G V label' k = some t), shareCap G c V label' sleeve x k) :
    ∃ w : StockEnd F a.key → StockEnd H a.key → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = i.mass / 2) ∧ (∀ j, ∑ i, w i j = j.mass / 2) ∧
      (∑ i, ∑ j, w i j) = c a.edge * (if a.bit then x a.edge else 1-x a.edge) ∧
      ∀ (i : StockEnd F a.key) (j : StockEnd H a.key),
        i.port.outside = j.port.gate.val ∧ j.port.outside = i.port.gate.val := by
  classical
  have edges : a.edge = b.edge := congrArg Prod.fst same
  have bits : a.bit = b.bit := congrArg Prod.snd same
  have hu : ¬ ((G.edge a.edge).1 ∈ U ∧ (G.edge a.edge).2 ∈ U) := by
    rcases a.joins with h|h <;> simp [h,a.exterior]
  have hv : ¬ ((G.edge a.edge).1 ∈ V ∧ (G.edge a.edge).2 ∈ V) := by
    rw [edges]
    rcases b.joins with h|h <;> simp [h,b.exterior]
  have left := stockEnd_share c sleeve x F a marked capF fullF
  have right := stockEnd_share c sleeve x H b (edges ▸ marked) capH fullH
  have loads : load F (copyId G a.key) = load H (copyId G a.key) := by
    rw [← stockEnd_sum F a.key hu,← stockEnd_sum H a.key hv,left,same,edges,bits,right]
  obtain ⟨w,nn,row,col,ends⟩ := match_real_stocks F H nonnegF nonnegH separate a.key hu hv loads
  refine ⟨fun i j => w i j / 2,fun i j => div_nonneg (nn i j) (by norm_num),
    fun i => by rw [← Finset.sum_div,row],fun j => by rw [← Finset.sum_div,col],?_,ends⟩
  have scales (i : StockEnd F a.key) : (∑ j, w i j / 2) = i.mass / 2 := by rw [← Finset.sum_div,row]
  simp_rw [scales]
  rw [← Finset.sum_div,left]
  ring

end Multiflow.DoubleClique.CutParity.Recovery
