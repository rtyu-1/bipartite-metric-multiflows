import Multiflow.Existence.Reassembly.DoubleCliqueTwoSideIntegral
import Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks
import Multiflow.Algorithm.Certificates.DoubleCliqueCertifiedValue

/-! The three scalar queries in the integral small-part algorithm. At every
ordinary vertex of a cleaned unit K₂,r input they find a lossless split;
the physical child has fewer vertices and any integral optimum lifts. -/
namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartScan
open EdgePriceQuery ForkValueScan

variable {r : ℕ} {G : Network 2 r} {c : Fin G.nE → ℕ}

/-- The actual readout from the rational LP certificates. -/
def read (answer : (H : Network 2 r) → (Fin H.nE → ℕ) → Answer H)
    (H : Network 2 r) (d : Fin H.nE → ℕ) := (answer H d).doubled

/-- Three physical split tests at the requested gate, in increasing arm-ID
order. The input has already discarded inactive edge records. -/
def atGate (answer : (H : Network 2 r) → (Fin H.nE → ℕ) → Answer H)
    (normal : UnitFour G c) (loopless : PhysicalForks.Loopless G c)
    (v : Fin G.nV) (ordinary : ∀ t, v ≠ G.terminal t) : Option (Fin 3) :=
  queryScan (read answer) (read answer G c) (PhysicalForks.atVertex G c normal loopless v ordinary)

theorem succeeds (hr : 0 < r)
    (answer : (H : Network 2 r) → (Fin H.nE → ℕ) → Answer H)
    (ok : ∀ H d, (answer H d).check d = true)
    (normal : UnitFour G c) (unit : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c)
    (v : Fin G.nV) (ordinary : ∀ t, v ≠ G.terminal t) :
    ∃ i, atGate answer normal loopless v ordinary = some i := by
  let D := PhysicalForks.atVertex G c normal loopless v ordinary
  let W := read answer
  have dual (H : Network 2 r) := pinned_minmax H (by decide) hr
  have exactW (H : Network 2 r) := exactValue_of_checked H (by decide) hr (answer H) (ok H)
  obtain ⟨σ, _, F, _, J, optF, optJ, _, gain⟩ := exists_lossless_split D normal unit dual
  cases chosen : atGate answer normal loopless v ordinary with
  | some i => exact ⟨i,rfl⟩
  | none =>
    change queryScan W (W G c) D = none at chosen
    rw [queryScan_eq W exactW] at chosen
    have strict := (scan_none_iff W exactW D).mp chosen σ
    have bad : (((answer (D.permuted σ).network (D.permuted σ).capacity).doubled : ℕ) : ℝ)
        < (answer G c).doubled := by exact_mod_cast strict
    rw [(answer _ _).value_eq _ (ok _ _) J optJ,(answer _ _).value_eq _ (ok _ _) F optF,
        gain] at bad
    exact (lt_irrefl _ bad).elim

/-- A returned index identifies the smaller recursive graph. The lift
preserves the value of the particular integral optimum supplied by the caller. -/
theorem chosen_child (hr : 0 < r)
    (answer : (H : Network 2 r) → (Fin H.nE → ℕ) → Answer H)
    (ok : ∀ H d, (answer H d).check d = true)
    (normal : UnitFour G c) (loopless : PhysicalForks.Loopless G c)
    (v : Fin G.nV) (ordinary : ∀ t, v ≠ G.terminal t) {i : Fin 3}
    (hit : atGate answer normal loopless v ordinary = some i) :
    let P := child (PhysicalForks.atVertex G c normal loopless v ordinary) i
    UnitFour P.network P.capacity ∧ P.network.nV < G.nV ∧
      ∀ J : Stock P.network, Optimal P.network P.capacity J → OnGrid 1 J →
        ∃ F : Stock G, Optimal G c F ∧ OnGrid 1 F ∧ value F = value J := by
  let D := PhysicalForks.atVertex G c normal loopless v ordinary
  have dual (H : Network 2 r) := pinned_minmax H (by decide) hr
  have exactW (H : Network 2 r) := exactValue_of_checked H (by decide) hr (answer H) (ok H)
  change queryScan (read answer) (read answer G c) D = some i at hit
  rw [queryScan_eq (read answer) exactW D] at hit
  exact ⟨(child D i).unitFour normal,(child D i).fewer_vertices,
    lift_stock _ exactW D dual (by decide : 0 < 1) hit⟩

/-- On these small-part inputs, exhausting the entire physical graph scan
is equivalent to having no remaining ordinary vertex at all. -/
theorem scan_none_iff_terminal (hr : 0 < r)
    (answer : (H : Network 2 r) → (Fin H.nE → ℕ) → Answer H)
    (ok : ∀ H d, (answer H d).check d = true)
    (normal : UnitFour G c) (unit : ∀ e, c e = 1) (loopless : PhysicalForks.Loopless G c) :
    PhysicalForks.scan (read answer) G c normal loopless = none ↔
      ∀ v, ∃ t, v = G.terminal t := by
  rw [PhysicalForks.scan_none]
  constructor
  · intro miss v
    by_contra! ordinary
    obtain ⟨i,hit⟩ := succeeds hr answer ok normal unit loopless v ordinary
    have failed := miss v ordinary
    rw [← atGate, hit] at failed
    contradiction
  · intro terminal v ordinary
    obtain ⟨t,eq⟩ := terminal v
    exact (ordinary t eq).elim

end Multiflow.DoubleClique.Island.TwoSide.SmallPartScan
