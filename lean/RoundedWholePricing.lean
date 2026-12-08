import RoundedRootVisits
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedWholePrice

/-! One bound in the original capacity encoding controls the scalar calls of
every recursive mixed solver entered by either public half/quarter constructor. -/
namespace Multiflow.DoubleClique.RoundedWholePricing

open Island GeneratorRootBits RoundedMixed RoundedMixed.FrameVisits
open private backend from RoundedRootVisits
variable {n m : ℕ}

private def classification : MixedSharp.Classification := fun ha hb => AlgorithmFinal.classified ha hb

/-- Charge one if the actual arithmetic trace of a pricing request exceeds
the bound. A zero total preserves both the public path table and its work. -/
def AtRoot (r : RootCall) (W : ℕ) : Prop :=
  ∀ U, W≤U →
    solveFrames r (@badFee U) (@pricedFrame r (GeneratorChannels.inputSize r.graph) (@classification) (@badFee U))=
      RoundedMixed.solve (@classification) r.largeRed r.largeBlue r.graph r.capacity r.normal

/-- Root lists are reconstructed from the generator's actual work increments.
They preserve duplicate entries, and a successful grid check has an empty list. -/
def AtInput (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  (∀ r∈measuredGeneralCalls hn hm (@backend) c, AtRoot r W) ∧
    ∀ even : InnerEuler G c, ∀ r∈measuredFinishCalls hn hm (@backend) c even
      (RoundedOriginalSolver.certificate hn hm c), AtRoot r W

theorem AtInput.mono {hn : 0<n} {hm : 0<m} {G : Network n m} {c : Fin G.nE→ℕ} {W U : ℕ}
    (x : AtInput hn hm G c W) (h : W≤U) : AtInput hn hm G c U :=
  ⟨fun r hit upper room => x.1 r hit upper (h.trans room),
   fun even r hit upper room => x.2 even r hit upper (h.trans room)⟩

/-- The fee can be any natural-valued function of the queried graph and
capacity vector. Its sum counts the complete ordered list of this frame. -/
theorem frame_fee {r : RootCall} {N : ℕ} (fee : PriceFee) :
    FrameDifferential (root:=r) (N:=N) (@classification) (@fee)
      (@pricedFrame r N (@classification) (@fee)) := pricedFrame_exact (@classification) (@fee)

theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      AtInput hn hm G c (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,bounds⟩ := original_scope
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  let W := C*(InputPolynomial.input G c)^k
  have applyAt (r : RootCall) (safe : ScopeAt r W) : AtRoot r W := by
    intro U h
    have larger : ScopeAt r U := by
      intro frame history a b H d probe
      exact ⟨(safe history probe).1, fun z hz => ((safe history probe).2 z hz).trans h⟩
    exact solve_bad_zero (@classification) r larger _ (frame_fee _)
  obtain ⟨general,euler⟩ := RoundedRootVisits.ordered hn hm c
  refine ⟨?_,?_⟩
  · intro r hit
    exact applyAt r (bounds hn hm G c r (.inl (general ▸ hit)))
  · intro even r hit
    exact applyAt r (bounds hn hm G c r (.inr ⟨even,(euler even) ▸ hit⟩))

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``frame_fee,``both] do
    let ax ← collectAxioms decl
    unless ax.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {ax}"

end Multiflow.DoubleClique.RoundedWholePricing
