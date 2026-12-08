import Multiflow.Model.Networks.DoubleCliqueTerminalBankSystem

/-! Transport half of each matched edge charge through the physical
bank system. The potential of a private terminal arm is its negative
fee, since its entire charge belongs to the local record that owns it. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island RealSewing
open scoped Classical
open private transfer weight_entrances from Multiflow.Existence.Reassembly.DoubleCliqueRealSewing

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (terminal : D.TerminalLinks (sleeve := sleeve) classify)

variable (sleeve) in
noncomputable def fullOrHalf (fee : Copies G → ℝ) (k : Copies G) : ℝ :=
  if sleeve k.1 then fee k / 2 else fee k

noncomputable def entryPotential (fee : Copies G → ℝ) :
    D.TerminalBankState (D.chosenKind classify) → ℝ
  | .inl i => fullOrHalf sleeve fee (D.bankSegment i).first.key
  | .inr p => -fee (D.liftedPort p.val.1).key

noncomputable def exitPotential (fee : Copies G → ℝ) :
    D.TerminalBankState (D.chosenKind classify) → ℝ
  | .inl i => if sleeve (D.bankSegment i).last.edge then fee (D.bankSegment i).last.key / 2 else 0
  | .inr _ => 0

theorem step_potential (fee : Copies G → ℝ) (s : D.TerminalBankState (D.chosenKind classify))
    (a : D.ExtendedChoice M classify s) :
    (next (D.terminalBankSystem M classify crossings terminal) s a).elim 0
      (D.entryPotential (sleeve := sleeve) classify fee) = D.exitPotential (sleeve := sleeve) classify fee s := by
  cases s with
  | inr p =>
    rw [D.extended_next_private]
    rfl
  | inl i =>
    rw [D.extended_next_bank]
    have hx : next (D.physicalBankSystem M classify crossings terminal) i a =
        (D.branchLink M classify crossings terminal i a).val.target D.bankBase D.bankSegment D.bankRoot D.bankHeight := by
      simp only [next,physicalBankSystem,realSystemOfMatches]
      generalize (D.branchLink M classify crossings terminal i a).val = l
      cases l <;> rfl
    have key := (D.branchLink M classify crossings terminal i a).property
    rw [hx]
    generalize (D.branchLink M classify crossings terminal i a).val = l at key ⊢
    have allowed := a.property
    cases l with
    | terminal atRoot eq =>
      change none = a.val at key
      rw [← key] at allowed
      change sleeve (D.bankSegment i).last.edge = false at allowed
      simp [PortMatch.target,exitPotential,allowed]
    | sleeve j sep same sameRoot len =>
      change some j.val.1 = a.val at key
      rw [← key] at allowed
      have marked : sleeve (D.bankSegment i).last.edge = true := allowed.1
      simp only [PortMatch.target,Option.map_some,Option.elim_some,entryPotential,exitPotential,marked,if_true]
      change fullOrHalf sleeve fee (D.bankSegment j).first.key = _
      rw [← same]
      simp [fullOrHalf,Arm.key,marked]

include crossings terminal
/-- Moving an endpoint charge across every transition changes neither the
total assembly cost nor any signed color charge. The source term here
is the proved physical source of the extended bank graph. -/
theorem balance_potential (fee : Copies G → ℝ) :
    let I := D.TerminalBankState (D.chosenKind classify)
    let v := D.entryPotential (sleeve := sleeve) classify fee
    let out := D.exitPotential (sleeve := sleeve) classify fee
    (∑ i : I, D.extendedSource M classify i * v i) + (∑ i : I, D.extendedMass i * out i) =
      ∑ i : I, D.extendedMass i * v i := by
  dsimp only
  let S := D.terminalBankSystem M classify crossings terminal
  let v := D.entryPotential (sleeve := sleeve) classify fee
  let out := D.exitPotential (sleeve := sleeve) classify fee
  have move := transfer S D.extendedMass v
  have product (i) : ∑ a, (D.extendedMass i * S.prob i a) * (next S i a).elim 0 v =
      D.extendedMass i * out i := by
    simp_rw [show ∀ a, (next S i a).elim 0 v = out i from D.step_potential M classify crossings terminal fee i]
    rw [← Finset.sum_mul,← Finset.mul_sum,S.total,mul_one]
  simp_rw [product] at move
  change (∑ i, D.extendedSource M classify i * v i) + (∑ i, D.extendedMass i * out i) = _
  rw [← move,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro i
  rw [← add_mul,D.terminalBankSystem_balance M classify crossings terminal]

/-- Subtract both endpoint potentials from each center and add the
entry-minus-exit difference to each bank. This identity holds for any
center indexing with the correct physical source at each state. -/
theorem correct_center_costs {J : Type} [Fintype J]
    (left right : J → D.TerminalBankState (D.chosenKind classify)) (w mid : J → ℝ)
    (bank : D.TerminalBankState (D.chosenKind classify) → ℝ) (fee : Copies G → ℝ)
    (sources : ∀ i, entrances left right w i = D.extendedSource M classify i) :
    let v := D.entryPotential (sleeve := sleeve) classify fee
    let out := D.exitPotential (sleeve := sleeve) classify fee
    (∑ j, w j * mid j) + (∑ i, D.extendedMass i * bank i) =
    (∑ j, w j * (mid j - (v (left j) + v (right j)))) +
      ∑ i, D.extendedMass i * (bank i + v i - out i) := by
  let v := D.entryPotential (sleeve := sleeve) classify fee
  let entrance := weight_entrances left right w v
  simp_rw [sources] at entrance
  have transfer := D.balance_potential M classify crossings terminal fee
  dsimp only at transfer ⊢
  change (∑ i, D.extendedSource M classify i * v i) + _ = _ at transfer
  rw [entrance] at transfer
  dsimp only [v] at transfer
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at transfer ⊢
  linarith

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
