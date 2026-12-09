import Multiflow.Existence.InternalEdges.DoubleCliqueComponentTests
import Multiflow.Existence.InternalEdges.DoubleCliqueIslandRounding

/-! Round the strict local witnesses of a priced obstruction. An optimal
integer stock at a core site fills each individual physical stub. -/
namespace Multiflow.DoubleClique.Island

open Finset CutParity CutParity.Restriction PortGeometry

private theorem full_at_core {p q : ℕ} {H : Network p q} (J : LocalIsland H) (s : Site p q)
    (hs : CoreSite s) (d : Fin H.nE → ℕ) (F : Stock H) (feas : Feasible H d F)
    (top : value F = J.constantRow s (fun e => (d e : ℝ))) :
    ∀ e t, J.stub e = some t → load F e = (d e : ℝ) := by
  obtain ⟨f,row⟩ := J.constant_row_realized s
  have tight : value F = dualCost H d (lengthOf (G := H) f.val) := top.trans (row _).symm
  intro e t he
  have atEdge := row (fun j => if j = e then (1 : ℝ) else 0)
  simp only [LocalIsland.constantRow,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,he] at atEdge
  apply full_of_positive_price (pinned_admissible f.val f.property) feas tight
  rw [atEdge]
  have different : natural t ≠ s := by cases hs <;> cases t <;> simp [natural]
  have positive := Nat.pos_of_ne_zero (fun hz => different ((siteDist_eq_zero _ _).mp hz))
  positivity

theorem center_ceiling {n m p q : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (base : ↥U) (conn : ∀ v : ↥U, ∃ xs, G.WalksTo base.val xs v.val ∧ ∀ w ∈ xs.map Prod.snd, w ∈ U) :
    let J := physicalIsland G U label base conn
    let d := localCap G c U label
    J.constantRow .center (fun e => (d e : ℝ)) = terminalCeiling (localNetwork G U label) d := by
  dsimp only
  rw [LocalIsland.constantRow_by_root]
  unfold terminalCeiling
  apply sum_congr rfl
  intro t _
  rw [physical_rootMass,doubled_root_degree,Nat.cast_add]
  have dist : siteDist (natural t) .center = 2 := by cases t <;> rfl
  rw [dist]
  norm_num

variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)

/-- Return integer weights on the original physical local routes at a
neutral site, with the measured dominance supplied by the rank argument. -/
theorem neutral_grid_of_strict {p q : ℕ} (red : EulerBound 2 q 1) (blue : EulerBound 2 p 1)
    (x : Fin G.nV) (ox : Ordinary G x) (labels : Fin G.nE → Bool → Terminal p q)
    (strict : StrictLocalOptimum c x ox labels .center) :
    let H := localNetwork G (zeroComponent G c x) labels
    let d := localCap G c (zeroComponent G c x) labels
    let J := zeroComponentIsland G c x ox labels
    ((∃ a, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) a = 0) ∨
      (∃ b, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inr i)) b = 0)) →
    ∃ F : Stock H, Optimal H d F ∧ OnGrid 1 F ∧ SaturatedPairing H d F ∧
      ∀ e t, J.stub e = some t → load F e = (d e : ℝ) := by
  let U := zeroComponent G c x
  let H := localNetwork G U labels
  let d := localCap G c U labels
  let J := zeroComponentIsland G c x ox labels
  have mass (t) : J.rootMass (fun e => (d e : ℝ)) t = (degree H d (H.terminal t) : ℝ) := by
    rw [doubled_root_degree,Nat.cast_add]
    apply physical_rootMass
  have top : J.constantRow .center (fun e => (d e : ℝ)) = terminalCeiling H d := by apply center_ceiling
  obtain ⟨R,opt,attains,_⟩ := strict
  have sat := (ceiling_iff_saturated opt.1).mp (attains.trans top)
  change ((∃ a, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) a = 0) ∨ _) → _
  intro dom
  have round : ∃ F : Stock H, Feasible H d F ∧ SaturatedPairing H d F ∧ OnGrid 1 F := by
    have euler := doubled_local_innerEuler G c U labels
    rcases dom with ⟨a,ha⟩ | ⟨b,hb⟩
    · apply Pooling.integral_saturation_of_dominant_red red d euler a _ R opt.1 sat
      simp only [dominance,mass,sub_eq_zero] at ha
      exact_mod_cast ha.symm
    · apply Pooling.integral_saturation_of_dominant_blue blue d euler b _ R opt.1 sat
      change dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inr i)) b = 0 at hb
      simp only [dominance,mass,sub_eq_zero] at hb
      exact_mod_cast hb.symm
  obtain ⟨F,valid,full,grid⟩ := round
  have val := (ceiling_iff_saturated valid).mpr full
  exact ⟨F,⟨valid,fun S hs => (value_le_ceiling hs).trans_eq val.symm⟩,grid,full,
    full_at_core J .center .center d F valid (val.trans top.symm)⟩

theorem pooled_grid_of_strict (two : EulerBound 2 2 1) (x : Fin G.nV) (ox : Ordinary G x)
    (labels : Fin G.nE → Bool → Terminal 2 2) (s : Site 2 2) (hs : CoreSite s)
    (strict : StrictLocalOptimum c x ox labels s) :
    let H := localNetwork G (zeroComponent G c x) labels
    let d := localCap G c (zeroComponent G c x) labels
    let J := zeroComponentIsland G c x ox labels
    ∃ F : Stock H, Optimal H d F ∧ OnGrid 1 F ∧ value F = J.constantRow s (fun e => (d e : ℝ)) ∧
      ∀ e t, J.stub e = some t → load F e = (d e : ℝ) := by
  obtain ⟨R,best,attains,_⟩ := strict
  obtain ⟨F,opt,grid⟩ := two _ _ (doubled_local_innerEuler G c (zeroComponent G c x) labels)
  have val := ((best.2 F opt.1).antisymm (opt.2 R best.1)).trans attains
  exact ⟨F,opt,grid,val,full_at_core _ s hs _ F opt.1 val⟩

end Multiflow.DoubleClique.Island

namespace Multiflow.DoubleClique.Island

open CutParity CutParity.Restriction PortGeometry
variable {n m : ℕ} {B : PricedCore n m} {fallback : Terminal n m}

private theorem round_choice {v : Fin B.G.nV} (ord : Ordinary B.G v)
    {p q : ℕ} {label : Fin B.G.nE → Bool → Terminal p q} {site : Site p q}
    (choice : ChosenSite B v fallback label site) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (square : EulerBound 2 2 1) (strict : StrictLocalOptimum B.c v ord label site) :
    let U := zeroComponent B.G B.c v
    let J := zeroComponentIsland B.G B.c v ord label
    let H := localNetwork B.G U label
    let d := localCap B.G B.c U label
    ((∀ f ∈ minimizers B.G B.c, f.val v = .center) →
      (∃ a, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) a = 0) ∨
      (∃ b, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inr i)) b = 0)) →
    ∃ F : Stock H, Optimal H d F ∧ OnGrid 1 F ∧ value F = J.constantRow site (fun e => (d e : ℝ)) ∧
      ∀ e t, J.stub e = some t → load F e = (d e : ℝ) := by
  cases choice with
  | center hc =>
    dsimp only
    intro h
    obtain ⟨F,opt,grid,_,full⟩ := neutral_grid_of_strict B.c red blue v ord _ strict (h hc)
    obtain ⟨R,best,exactR,_⟩ := strict
    exact ⟨F,opt,grid,((best.2 F opt.1).antisymm (opt.2 R best.1)).trans exactR,full⟩
  | midpoint a b _ =>
    dsimp only
    intro _
    apply pooled_grid_of_strict B.c square v ord _ _ _ strict
    unfold pooledSite
    split
    · exact .midpoint 0 0
    · exact .center

/-- All component stocks can be chosen integer with the physical stubs
full, once an equality at a root is known on each all-center component. -/
theorem integral_component_stocks (T : (U : Component B.G B.c) → ComponentTest B U fallback)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (square : EulerBound 2 2 1)
    (owners : ∀ U, let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      (∀ f ∈ minimizers B.G B.c, f.val t.base = .center) →
        (∃ a, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) a = 0) ∨
        (∃ b, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inr i)) b = 0)) :
    ∃ F : (U : Component B.G B.c) → Stock (T U).network.graph, ∀ U,
      let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      Optimal (T U).network.graph d (F U) ∧ OnGrid 1 (F U) ∧
        value (F U) = J.constantRow t.site (fun e => (d e : ℝ)) ∧
        ∀ e r, J.stub e = some r → load (F U) e = (d e : ℝ) := by
  have atIsland (U : Component B.G B.c) := round_choice (T U).ordinary (T U).chosen
    red blue square (T U).strictStock (owners U)
  exact ⟨fun U => (atIsland U).choose,fun U => (atIsland U).choose_spec⟩

end Multiflow.DoubleClique.Island
