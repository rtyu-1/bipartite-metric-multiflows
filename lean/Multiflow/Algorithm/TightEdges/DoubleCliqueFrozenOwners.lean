import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRounding

/-! An owner on a neutral frozen block can be found by testing its physical
terminal degrees. The rank proof applies to the particular accepted local
layouts and hence proves that this finite test succeeds. -/
namespace Multiflow.DoubleClique.Island.Frozen
open CutParity CutParity.Restriction PortGeometry SignedRows GeneratorAssembly
open private pricedCore componentDuality sewTests from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRounding
variable {n m : ℕ} (B : Instance n m) (normal : UnitFour B.G B.c)
variable (connected : Connected B) (nonempty : B.cut ≠ []) (hn : 2≤n) (hm : 2≤m)
variable {fallback : Terminal n m}
set_option maxHeartbeats 1200000
include hn hm in
private noncomputable def asTest {U : Component B.G B.c} (t : Block B U fallback) :
    ComponentTest (pricedCore B normal connected nonempty (pinned_minmax B.G (by omega) (by omega))) U fallback := by
  let K := pricedCore B normal connected nonempty (pinned_minmax B.G (by omega) (by omega))
  have allDual (H : Network n m) : PinnedDuality H := pinned_minmax H (by omega) (by omega)
  have core := fun v hv f hf => K.core f hf v hv
  have chosen {v} {p q : ℕ} {label : Fin B.G.nE → Bool → Terminal p q} {site}
      (layout : Layout B v fallback label site) : ChosenSite K v fallback label site := by
    cases layout with
    | center h => exact .center h
    | midpoint a b h => exact .midpoint a b h
  have tags {v} {p q : ℕ} {label : Fin B.G.nE → Bool → Terminal p q} {site}
      (layout : Layout B v fallback label site) : MassTags K.toUnitCore (zeroComponent B.G B.c v) label := by
    cases layout with
    | center h =>
      obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price B.c (allDual _)
      apply center_mass_tags_of_traffic K.toUnitCore hn hm allDual core F opt _ v fallback
      intro e b
      obtain ⟨red,blue⟩ := K.halves F opt e.val e.property.1 e.property.2.1
      cases b <;> norm_num [red,blue]
    | midpoint a b h => exact obstruction_pooled_mass_tags K.toUnitCore (allDual B.G) core v a b
  exact ⟨t.base,t.ordinary,t.vertices,t.p,t.q,t.label,t.site,chosen t.shape,t.strict (allDual B.G),
    t.vertices.symm ▸ tags t.shape⟩

include normal connected nonempty hn hm in
/-- At least one bank owner attains exactly half its own side's total degree. -/
theorem center_owner (nd : NoSleeves.NoDirect B.c)
    (T : (U : Component B.G B.c) → Block B U fallback) (U : Component B.G B.c)
    (center : ∀ f∈minimizers B.G B.c,f.val (T U).base=.center) :
    let t := T U
    let H := t.graph
    let d := t.caps
    (∃ a, 2*degree H d (H.terminal (.inl a)) = ∑ i, degree H d (H.terminal (.inl i))) ∨
    (∃ b, 2*degree H d (H.terminal (.inr b)) = ∑ i, degree H d (H.terminal (.inr i))) := by
  let physical (H : Network n m) := pinned_minmax H (by omega : 0<n) (by omega : 0<m)
  let K := pricedCore B normal connected nonempty (physical B.G)
  let tests := fun V => asTest B normal connected nonempty hn hm (T V)
  have owners := center_owners_of_sewing K tests hn hm (fun V => componentDuality (tests V) hn hm)
    (sewTests B normal connected nonempty (physical B.G) tests nd)
  let t := T U
  let J := t.island
  let H := t.graph
  let d := t.caps
  have h : (∃ a, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) a=0) ∨
      (∃ b, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inr i)) b=0) := owners U center
  have mass (z) : J.rootMass (fun e => (d e : ℝ)) z = (degree H d (H.terminal z) : ℝ) := by
    rw [doubled_root_degree,Nat.cast_add]
    apply physical_rootMass
  rcases h with ⟨a,ha⟩ | ⟨b,hb⟩
  · left; refine ⟨a,?_⟩
    simp only [dominance,mass,sub_eq_zero] at ha
    exact_mod_cast ha.symm
  · right; refine ⟨b,?_⟩
    simp only [dominance,mass,sub_eq_zero] at hb
    exact_mod_cast hb.symm

end Multiflow.DoubleClique.Island.Frozen
