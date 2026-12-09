import Multiflow.Algorithm.PathRecovery.DoubleCliquePureCutRows
import Multiflow.Optimization.SupportReduction.DoubleCliqueRankRounding

/-! Extract the actual balance rows at the half point of a chosen
component without assuming rank or a generator for its price equations. -/
namespace Multiflow.DoubleClique.Island.LayoutTest

open Finset SignedRows CutParity CutParity.Restriction PortGeometry
variable {n m : ℕ} {B : LayoutCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : LayoutTest B U fallback)

def Generates (r : Fin T.p) (b : Fin T.q) (k : Kind) : Prop :=
  let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
  let N := T.network
  let C := N.capacity (fun _ => 1/2)
  balanced k (dominance (fun i => J.rootMass C (.inl i)) r) (dominance (fun j => J.rootMass C (.inr j)) b) ∧
    ∀ z, homogeneous ((T.ledger r b k).bank B.c Subtype.val) z → ∀ f,
      shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec (fun _ => 1/2) f →
      (shareRows N.graph N.slope N.targetSlope).mulVec z f = 0

theorem center_generators (hs : T.site = .center) (r0 : Fin T.p) (b0 : Fin T.q) :
    ∃ r b k, k ≠ .difference ∧ T.Generates r b k := by
  obtain ⟨A,D,ac,dc,atight,dtight,active⟩ := T.measured_active hs
  obtain ⟨a,b,k,hk,rows⟩ := choose_neutral_equations r0 b0 A D ac dc
  refine ⟨a,b,k,hk,(rows _ _).mpr ⟨atight,dtight⟩,?_⟩
  intro z kernel
  obtain ⟨hr,hb⟩ := T.physical_directions a b k z
  let bank := (T.ledger a b k).bank B.c Subtype.val
  have eq : balanced k (dot (raw bank true) z) (dot (raw bank false) z) := kernel
  have scale (u v : ℝ) : balanced k u v → balanced k (2*u) (2*v) := by
    cases k <;> simp [balanced]
  let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
  let x (i) := dominance (fun j => J.rootMass (T.network.change z) (.inl j)) i
  let y (i) := dominance (fun j => J.rootMass (T.network.change z) (.inr j)) i
  have vanish : balanced k (x a) (y b) := by
    change x a = _ at hr
    change y b = _ at hb
    rw [hr,hb]
    exact scale _ _ eq
  exact active z ((rows x y).mp vanish).1 ((rows x y).mp vanish).2

theorem pooled_pure_generators (v : Fin B.G.nV) (ov : Ordinary B.G v)
    (uv : U.val = zeroComponent B.G B.c v) (a : Fin n) (b : Fin m)
    (pure : ∀ f ∈ minimizers B.G B.c, f.val v = .midpoint a b)
    (chosen : LayoutSite B v fallback (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b))
    (strict : StrictLocalOptimum B.c v ov (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b))
    (tags : MassTags B.toUnitCore U.val (pooledLabel B.c (zeroComponent B.G B.c v) a b)) :
    let t : LayoutTest B U fallback := ⟨v,ov,uv,2,2,_,_,chosen,strict,tags⟩
    t.Generates 0 0 .difference := by
  classical
  let t : LayoutTest B U fallback := ⟨v,ov,uv,2,2,_,_,chosen,strict,tags⟩
  let J := zeroComponentIsland B.G B.c v ov t.label
  let C := t.network.capacity (fun _ => 1/2)
  let bank := (t.ledger 0 0 .difference).bank B.c Subtype.val
  have site : t.site = .midpoint 0 0 := by
    change pooledSite B.c v a b = .midpoint 0 0
    exact if_pos pure
  obtain ⟨F,best,attains,slack⟩ := t.strictStock
  have cap : ∀ e, load F e ≤ C e := by
    dsimp only [C]
    rw [t.base_capacity]
    exact best.1.2
  have full : value F = J.constantRow (.midpoint 0 0) C := by
    dsimp only [C]
    rw [t.base_capacity,← site]
    exact attains
  have strictSlack : ∀ e, J.stub e = none → (t.network.graph.edge e).1 ≠ (t.network.graph.edge e).2 →
      load F e < C e := by
    dsimp only [C]
    rw [t.base_capacity]
    exact slack
  have opposite (e : Sleeve B.toUnitCore) (he : bank.incident e = true) :
      bank.redPlus e = !bank.bluePlus e := by
    have vis : 0 < stub B.G B.c (zeroComponent B.G B.c v) e.val := of_decide_eq_true he
    have hu : 0 < stub B.G B.c U.val e.val := by rwa [uv]
    have cls := pure_copy_labels B.c v a b pure B.core e.val e.property.1 vis
    have facts := tags.choose_spec.choose_spec
    have r1 : tags.choose e = 1 := Sum.inl.inj ((facts.2.1 e hu).symm.trans cls.1)
    have b1 : tags.choose_spec.choose e = 1 := Sum.inr.inj ((facts.2.2 e hu).symm.trans cls.2)
    change decide (tags.choose e ≠ (0 : Fin 2)) = !decide (tags.choose_spec.choose e = (0 : Fin 2))
    rw [r1,b1]
    decide
  change t.Generates 0 0 .difference
  refine ⟨pure_balance_at_target J C F best.1.1 cap full,?_⟩
  intro z hz f hf
  obtain ⟨dr,db⟩ := pure_raw_zero bank rfl opposite z hz
  obtain ⟨r,b'⟩ := t.physical_directions 0 0 .difference z
  change dominance (fun i => J.rootMass (t.network.change z) (.inl i)) 0 = 2 * dot (raw bank true) z at r
  change dominance (fun i => J.rootMass (t.network.change z) (.inr i)) 0 = 2 * dot (raw bank false) z at b'
  rw [dr,mul_zero] at r
  rw [db,mul_zero] at b'
  have target : affineAmount t.network.target t.network.targetSlope (fun _ => 1/2) = value F := by
    rw [t.target_value,site]
    exact full.symm
  have price := target.symm.trans ((t.network.tight_price _ f).mp hf)
  have dir := pure_active_direction J C (t.network.change z) F best.1.1 cap strictSlack r b' f price
  rw [t.network.derivative]
  apply sub_eq_zero.mpr
  apply dir.trans
  rw [← site]
  exact t.target_change z

/-- Each chosen physical test has a balance generator. A true center
component always uses one of the neutral kinds. A genuinely pure pooled
midpoint uses the difference row. -/
theorem generators_of_layout (hn : 0 < n) (hm : 0 < m) :
    ∃ r b k, ((∀ f ∈ minimizers B.G B.c, f.val T.base = .center) → k ≠ .difference) ∧
      T.Generates r b k := by
  classical
  rcases T with ⟨v,ov,uv,p,q,label,site,chosen,strict,tags⟩
  cases chosen with
  | center h =>
    let t : LayoutTest B U fallback := ⟨v,ov,uv,n,m,_,_,.center h,strict,tags⟩
    obtain ⟨r,b,k,hk,gen⟩ := t.center_generators rfl ⟨0,hn⟩ ⟨0,hm⟩
    exact ⟨r,b,k,fun _ => hk,gen⟩
  | midpoint a b h =>
    let t : LayoutTest B U fallback := ⟨v,ov,uv,2,2,_,_,.midpoint a b h,strict,tags⟩
    by_cases pure : ∀ f ∈ minimizers B.G B.c, f.val v = .midpoint a b
    · refine ⟨0,0,.difference,?_,pooled_pure_generators v ov uv a b pure (.midpoint a b h) strict tags⟩
      intro center
      obtain ⟨f,hf,mid⟩ := h
      have eq : (Site.center : Site n m) = .midpoint a b := (center f hf).symm.trans mid
      cases eq
    · have hs : t.site = .center := by
        change pooledSite B.c v a b = .center
        exact if_neg pure
      obtain ⟨r,b',k,hk,gen⟩ := t.center_generators hs 0 0
      exact ⟨r,b',k,fun _ => hk,gen⟩

end Multiflow.DoubleClique.Island.LayoutTest

namespace Multiflow.DoubleClique.Island.ComponentTest

open Finset SignedRows CutParity CutParity.Restriction PortGeometry
variable {n m : ℕ} {B : PricedCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : ComponentTest B U fallback)

def Generates (r : Fin T.p) (b : Fin T.q) (k : Kind) : Prop :=
  let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
  let N := T.network
  let C := N.capacity (fun _ => 1/2)
  balanced k (dominance (fun i => J.rootMass C (.inl i)) r) (dominance (fun j => J.rootMass C (.inr j)) b) ∧
    ∀ z, homogeneous ((T.ledger r b k).bank B.c Subtype.val) z → ∀ f,
      shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec (fun _ => 1/2) f →
      (shareRows N.graph N.slope N.targetSlope).mulVec z f = 0

theorem center_generators (hs : T.site = .center) (r0 : Fin T.p) (b0 : Fin T.q) :
    ∃ r b k, k ≠ .difference ∧ T.Generates r b k :=
  T.toLayout.center_generators hs r0 b0

theorem pooled_pure_generators (v : Fin B.G.nV) (ov : Ordinary B.G v)
    (uv : U.val = zeroComponent B.G B.c v) (a : Fin n) (b : Fin m)
    (pure : ∀ f ∈ minimizers B.G B.c, f.val v = .midpoint a b)
    (chosen : ChosenSite B v fallback (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b))
    (strict : StrictLocalOptimum B.c v ov (pooledLabel B.c (zeroComponent B.G B.c v) a b) (pooledSite B.c v a b))
    (tags : MassTags B.toUnitCore U.val (pooledLabel B.c (zeroComponent B.G B.c v) a b)) :
    let t : ComponentTest B U fallback := ⟨v,ov,uv,2,2,_,_,chosen,strict,tags⟩
    t.Generates 0 0 .difference :=
  LayoutTest.pooled_pure_generators (B:=B.layout) v ov uv a b pure chosen.toLayout strict tags

/-- Each chosen physical test has a balance generator. A true center
component always uses one of the neutral kinds. A genuinely pure pooled
midpoint uses the difference row. -/
theorem generators_of_layout (hn : 0 < n) (hm : 0 < m) :
    ∃ r b k, ((∀ f ∈ minimizers B.G B.c, f.val T.base = .center) → k ≠ .difference) ∧
      T.Generates r b k :=
  T.toLayout.generators_of_layout hn hm

end Multiflow.DoubleClique.Island.ComponentTest
