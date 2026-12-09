import Multiflow.Center.Configuration.DoubleCliqueExtendedCentersSlots

/-! Assemble all positive physical center events on their actual banks.
The numerical bill sums over the unfiltered set of possible centers. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry Sewing RealSewing
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (dual : PinnedDuality G)
  (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
  (terminal : D.TerminalLinks (sleeve := sleeve) classify)
  (entrance : ∀ i, entrances (D.centerLeft classify) (D.centerRight classify) (D.centerWeight M classify) i =
    D.extendedSource M classify i)

noncomputable def physicalAssembly :
    Assembly (D.terminalBankSystem M classify crossings terminal) (D.PositiveSlot M classify) (cutScale G c) where
  left z := D.centerLeft classify z.val
  right z := D.centerRight classify z.val
  centerWeight z := D.centerWeight M classify z.val
  nonneg z := z.property.le
  mass := D.extendedMass
  middle z := (D.realizeSlot M classify crossings dual original z.val z.property).middle.walk
    D.extendedBase D.extendedSegment D.extendedHeight
  tight z := (D.realizeSlot M classify crossings dual original z.val z.property).middle.price
    D.extendedBase D.extendedSegment D.extendedHeight
  balance i := by
    rw [D.positive_entrances,entrance]
    exact D.terminalBankSystem_balance M classify crossings terminal i

local notation "P" => D.physicalAssembly M classify crossings dual original terminal entrance

theorem physicalAssembly_proper : ∀ z ∈ (P).journeys, z.2.Proper := by
  apply Assembly.proper_of_banks _ (physical_banks_one_terminal D.extendedBase D.extendedSegment D.extendedRoot
    D.extendedHeight (D.extendedLink M classify crossings terminal) D.extendedMass (D.extendedMass_positive classify)
    (D.extendedShare M classify) (fun i a => (D.extendedShare_positive M classify i a).le)
    (D.extendedShare_sum M classify crossings))
  · intro z
    exact (D.realizeSlot M classify crossings dual original z.val z.property).middle.ordinary _ _ _
  · intro z
    exact (D.realizeSlot M classify crossings dual original z.val z.property).distinct

/-- Finite numerical bill, with both centers and banks marked by the
true terminal reached on their left or root-facing end. -/
noncomputable def slotsBill (fee : Fin G.nE → ℕ) (mark : Terminal n m → ℝ) : ℝ :=
  (∑ z, D.centerWeight M classify z *
    ((D.centerFee classify fee z : ℝ) * mark (D.extendedRoot (D.centerLeft classify z)))) +
    ∑ i : D.CState classify, D.extendedMass i * (mark (D.extendedRoot i) * ((D.extendedSegment i).toOutside.price fee : ℝ))

private theorem positive_center_bill (fee : Fin G.nE → ℕ) (mark : Terminal n m → ℝ) :
    (∑ z : D.PositiveSlot M classify, (P).centerWeight z *
      ((((P).middle z).price fee : ℝ) * mark (D.extendedRoot ((P).left z)))) =
    ∑ z, D.centerWeight M classify z * ((D.centerFee classify fee z : ℝ) *
      mark (D.extendedRoot (D.centerLeft classify z))) := by
  rw [← D.sum_positive_slots M classify _ (fun z h => by simp [h])]
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg (fun a : ℕ => D.centerWeight M classify z.val *
    ((a : ℝ) * mark (D.extendedRoot (D.centerLeft classify z.val))))
  exact (D.realizeSlot M classify crossings dual original z.val z.property).cost fee

theorem physicalAssembly_edgeMass (e : Fin G.nE) :
    (P).edgeMass e = D.slotsBill M classify (fun f => if f = e then 1 else 0) (fun _ => 1) := by
  let l := fun f : Fin G.nE => if f = e then 1 else 0
  have center := D.positive_center_bill M classify crossings dual original terminal entrance l (fun _ => 1)
  simp only [mul_one] at center
  unfold Assembly.edgeMass slotsBill
  simp only [mul_one,one_mul]
  apply congrArg₂ (· + ·) center
  apply Finset.sum_congr rfl
  intro i _
  have bank := bank_bill D.extendedBase D.extendedSegment D.extendedRoot D.extendedHeight
    (D.extendedLink M classify crossings terminal) D.extendedMass (D.extendedMass_positive classify)
    (D.extendedShare M classify) (fun i a => (D.extendedShare_positive M classify i a).le)
    (D.extendedShare_sum M classify crossings) l i 1
  simpa only [one_mul] using bank

theorem physicalAssembly_red (scale : 0 < cutScale G c)
    (adm : Admissible G (fun e => (cutLength c e : ℝ) / cutScale G c))
    (cap : ∀ e, (P).edgeMass e ≤ c e) (full : ∀ e, 0 < cutLength c e → (P).edgeMass e = c e)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (priced : 0 < cutLength c e)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2)) :
    tagColorLoad (routeStock (P).journeys) e (fun r => terminalBlue r.src) false =
      D.slotsBill M classify (fun f => if f = e then 1 else 0) (fun t => if !terminalBlue t then 1 else 0) := by
  let l := fun f : Fin G.nE => if f = e then 1 else 0
  let mark := fun s : Terminal n m => if !terminalBlue s then (1:ℝ) else 0
  have h := (P).red_sleeve c dual rfl scale adm cap full
    (fun z hz _ => D.physicalAssembly_proper M classify crossings dual original terminal entrance z hz)
    e ord priced core
  dsimp only at h
  rw [h]
  unfold slotsBill
  apply congrArg₂ (· + ·) (D.positive_center_bill M classify crossings dual original terminal entrance l mark)
  apply Finset.sum_congr rfl
  intro i _
  exact bank_bill D.extendedBase D.extendedSegment D.extendedRoot D.extendedHeight
    (D.extendedLink M classify crossings terminal) D.extendedMass (D.extendedMass_positive classify)
    (D.extendedShare M classify) (fun i a => (D.extendedShare_positive M classify i a).le)
    (D.extendedShare_sum M classify crossings) l i (mark (D.extendedRoot i))

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

