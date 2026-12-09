import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridSewingCenters
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBlocks

/-! Lemma 6.4, in original flow units. An uncut physical edge has a single
capacity shared by both of its occurrence IDs. Only a cut edge has distinct
red and blue capacities. -/

namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

open Island RealSewing
open scoped Classical

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
  (dual : PinnedDuality G) (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
  (terminal : D.TerminalLinks (sleeve := sleeve) classify)

local notation "entry" => D.center_entrances M classify crossings complete
local notation "assembly" => D.physicalAssembly M classify crossings dual original terminal entry

/-- Use original-edge capacity accounting to certify this particular sewn stock. -/
theorem pooled_sewn_stock (sat : D.Pooled sleeve x)
    (mark : ∀ e, 0 < c e → IsOrdinaryEdge G e → 0 < cutLength c e → sleeve e = true)
    (nd : NoSleeves.NoDirect c)
    (core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v)) :
    let S := routeStock (assembly).journeys
    Optimal G c S ∧ ∀ e, sleeve e = true →
      tagColorLoad S e (fun r => terminalBlue r.src) false = (c e : ℝ) * x e := by
  have nonnegative (r : D.Record) : 0 ≤ D.recordMass r :=
    div_nonneg (sat.nonnegative _ _ (List.get_mem _ _)) (by norm_num)
  have bounds (e : Fin G.nE) : (assembly).edgeMass e ≤ c e ∧
      (0 < cutLength c e → (assembly).edgeMass e = c e) := by
    have bill : (assembly).edgeMass e = D.physicalBill sleeve e := by
      rw [D.physicalAssembly_edgeMass,D.slotBill_uncolored,
        D.slots_cost_records M classify crossings complete terminal nonnegative]
      simpa [coreCost,apply_ite (fun j : ℕ => (j : ℝ))] using D.records_edge good e
    rw [bill]
    exact D.pooled_budget sat good mark nd e
  obtain ⟨scale,adm,_⟩ := all_minimizers_price c dual
  let cap := fun e => (bounds e).1
  let full := fun e => (bounds e).2
  refine ⟨((assembly).optimal scale c adm cap full).1,?_⟩
  intro e he
  obtain ⟨ord,priced⟩ := good e he
  let key : Key (G := G) sleeve := ⟨(e,true),he⟩
  have red := D.physicalAssembly_red M classify crossings dual original terminal entry scale adm cap full
    e ord priced (fun f hf => ⟨core f hf _ ord.1,core f hf _ ord.2⟩)
  change _ = D.slotsBill M classify _ redRoot at red
  dsimp only
  rw [red,D.slotBill_red M classify crossings dual original e ord priced,
    D.slots_cost_records M classify crossings complete terminal nonnegative]
  exact (D.records_copy key good).trans (D.pooled_copy sat good key)

theorem matched_grid {k : ℕ} (hk : 0 < k) (atom : D.GridAtomic k)
    (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1 / (k : ℝ)) :
    OnGrid k (routeStock (assembly).journeys) := by
  apply Assembly.onGrid_of_unit_branches
  · exact D.grid_prob M hk atom traffic classify crossings terminal
  · exact fun j => D.grid_centerGrid M hk atom traffic classify j.val

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Restriction CutParity.Recovery LocalStocks PortGeometry RealSewing
open private rebase_class from Multiflow.Algorithm.FlowAssembly.DoubleCliqueRoutedStocks
open private stub_of_arm share_of_arm from Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryShares

namespace BalancedCut

variable {n m : ℕ} {B : BalancedCut n m} {fallback : Terminal n m}
  {U : Component B.G B.c}

namespace Block

/-- A local flow in original units. On an uncut edge only the combined load
of the two occurrence IDs is constrained. On the boundary its physical load
is saturated; cut edges additionally have the specified two color loads. -/
def PhysicalPacking (T : Block B U fallback) (x : Fin B.G.nE → ℝ) (F : Stock T.graph) : Prop :=
  (∀ z ∈ F, 0 ≤ z.2) ∧
  PhysicalLoads B.c (zeroComponent B.G B.c T.base) (pricedSleeve B.c) x
    (fun z => load F (copyId B.G z)) ∧
  ∀ z ∈ F, 0 < z.2 → SegmentClass B.c (segmentOf z.1)

/-- On an original terminal boundary edge the occurrence bit changes neither
endpoint. Thus its two IDs in the stock representation describe one edge. -/
theorem uncut_boundary_label (T : Block B U fallback)
    (a : Arm B.G (zeroComponent B.G B.c T.base))
    (uncut : pricedSleeve B.c a.edge = false) : T.label a.edge false = T.label a.edge true := by
  obtain ⟨t,ht⟩ := a.terminal_of_unmarked uncut
  have ends := gates_of_crossing _ a.joins a.gate.property a.exterior
  obtain ⟨v,ov,vs,p,q,label,site,shape⟩ := T
  cases shape with
  | center h =>
    simp only [centerLabel,ends,ht,actualColor_terminal]
  | midpoint i j h =>
    change gates (zeroComponent B.G B.c v) a.edge = (a.gate.val,a.outside) at ends
    have color : actualColor B.G (gates (zeroComponent B.G B.c v) a.edge).2 false =
        actualColor B.G (gates (zeroComponent B.G B.c v) a.edge).2 true := by
      rw [ends,ht,actualColor_terminal,actualColor_terminal]
    unfold pooledLabel
    dsimp only
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [color]

theorem packing_of_half (T : Block B U fallback) (dual : PinnedDuality B.G)
    (x : Fin B.G.nE → ℝ) (half : ∀ e ∈ B.cut, x e = 1/2) :
    ∃ F : Stock T.graph, T.PhysicalPacking x F := by
  let V := zeroComponent B.G B.c T.base
  obtain ⟨F,opt,top,_⟩ := T.strict dual
  have ⟨full,paired⟩ := T.paid dual (fun i => (T.caps i : ℝ)) F opt.1.1 opt.1.2 top.ge
  let H := scale (1/2) F
  have localCapacity (e : Fin B.G.nE) (b : Bool) :
      (T.caps (copyId B.G (e,b)) : ℝ) =
        if (B.G.edge e).1 ∈ V ∨ (B.G.edge e).2 ∈ V then (B.c e : ℝ) else 0 := by
    simp [caps,localCap,copyId,V,apply_ite (fun a : ℕ => (a : ℝ))]
  have oneArm (a : Arm B.G V) (b : Bool) :
      load H (copyId B.G (a.edge,b)) = (B.c a.edge : ℝ) / 2 := by
    let arm : Arm B.G V := {a with bit := b}
    have touched : (B.G.edge a.edge).1 ∈ V ∨ (B.G.edge a.edge).2 ∈ V := by
      rcases a.joins with h|h <;> simp [h,a.gate.property]
    have f := full _ _ (stub_of_arm (label := T.label) arm)
    change load F (copyId B.G (a.edge,b)) = (T.caps (copyId B.G (a.edge,b)) : ℝ) at f
    rw [show H = scale (1/2) F from rfl,load_scale,f,localCapacity,if_pos touched]; ring
  refine ⟨H,?_,⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (by norm_num) (opt.1.1 q mem)
  · intro e
    have h := add_le_add (opt.1.2 (copyId B.G (e,false))) (opt.1.2 (copyId B.G (e,true)))
    rw [localCapacity,localCapacity] at h
    dsimp only [H]; rw [load_scale,load_scale]
    exact (by dsimp only [V] at h; linarith)
  · intro a
    rw [oneArm a false,oneArm a true]; ring
  · intro a mark
    change load H (copyId B.G (a.edge,a.bit)) = _
    rw [oneArm a a.bit,half a.edge ((B.marked_iff a.edge).mp mark)]
    cases a.bit <;> simp <;> ring
  · intro z hz pos
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hz
    change 0 < (1/2 : ℝ) * q.2 at pos
    exact paired q mem (by linarith)

end Block

variable (B) (dual : PinnedDuality B.G)
variable (T : (U : Component B.G B.c) → Block B U fallback)
variable {x : Fin B.G.nE → ℝ}

/-- Reindex the positive paths without changing their physical loads. Only the
record storage convention doubles their weights. -/
private theorem packingRecords {k : ℕ} (F : (U : Component B.G B.c) → Stock (T U).graph)
    (pack : ∀ U, (T U).PhysicalPacking x (F U)) :
    ∃ D : LocalStocks B.G B.c, D.Pooled (pricedSleeve B.c) x ∧
      (∀ r : D.Record, 0 < D.recordMass r → SegmentClass B.c (D.islandSegment r)) ∧
      ((∀ U, OnGrid k (F U)) → ∀ U, PhysicalGrid k (D.stock U)) := by
  classical
  have convertOne (U : Component B.G B.c) (t : Block B U fallback) (S : Stock t.graph)
      (h : t.PhysicalPacking x S) :
      ∃ H : Stock (localNetwork B.G U.val t.label), (∀ z ∈ H, 0 ≤ z.2) ∧
        PhysicalLoads B.c U.val (pricedSleeve B.c) x (fun z => load H (copyId B.G z) / 2) ∧
        (∀ z ∈ H, 0 < z.2 → SegmentClass B.c (baseVertex_eq U ▸ segmentOf z.1)) ∧
        (OnGrid k S → PhysicalGrid k H) := by
    obtain ⟨W,hW⟩ := U
    obtain ⟨v,ov,eq,p,q,label,site,shape⟩ := t
    dsimp only at eq
    subst W
    obtain ⟨nn,rules,paired⟩ := h
    refine ⟨scale 2 S,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (by norm_num) (nn w mem)
    · simpa only [load_scale,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using rules
    · intro z hz pos
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hz
      change 0 < 2 * w.2 at pos
      exact rebase_class (baseVertex_eq ⟨_,hW⟩) (baseVertex_ordinary _) (segmentOf w.1)
        (paired w mem (by linarith))
    · intro grid z hz
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hz
      simpa using grid w mem
  choose H nn loads paired grid using fun U => convertOne U (T U) (F U) (pack U)
  let D : LocalStocks B.G B.c := ⟨fun U => (T U).p,fun U => (T U).q,fun U => (T U).label,H⟩
  refine ⟨D,⟨nn,fun U => ?_⟩,?_,fun h U => grid U (h U)⟩
  · convert loads U using 1
    funext z
    exact D.copyUse_eq U z
  · rintro ⟨U,i⟩ pos
    apply paired U _ (List.get_mem _ _)
    change 0 < ((H U).get i).2 / 2 at pos
    linarith

include dual in
theorem grid_stock_of_packings {k : ℕ} (hk : 0 < k) (nd : NoSleeves.NoDirect B.c)
    (localFlows : ∀ U, ∃ F : Stock (T U).graph, (T U).PhysicalPacking x F ∧ OnGrid k F) :
    ∃ S : Stock B.G, Optimal B.G B.c S ∧ OnGrid k S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e := by
  choose F pack hgrid using localFlows
  obtain ⟨D,sat,cl,grid⟩ := packingRecords B T F pack
  obtain ⟨E,atom,full,paired⟩ := D.gridAtomize hk (grid hgrid) sat cl
  let classes := fun (r : E.Record) (_ : 0 < E.recordMass r) => paired r
  let M := E.gridMatching (good := B.good) hk atom full
  have traffic := E.gridMatching_traffic (good := B.good) hk atom full
  obtain ⟨opt,red⟩ := E.pooled_sewn_stock M classes (B.crossings dual E) E.priced_complete dual
    (portWitness B dual) (B.links dual E classes) full B.complete nd B.core
  have kg := E.matched_grid M classes (B.crossings dual E) E.priced_complete dual
    (portWitness B dual) (B.links dual E classes) hk atom traffic
  exact ⟨_,opt,kg,fun e he => by simpa only [B.one,Nat.cast_one,one_mul] using red e ((B.marked_iff e).mpr he)⟩

include dual in
theorem real_stock_of_packings (nd : NoSleeves.NoDirect B.c)
    (localFlows : ∀ U, ∃ F : Stock (T U).graph, (T U).PhysicalPacking x F) :
    ∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e := by
  choose F pack using localFlows
  obtain ⟨D,sat,cl,_⟩ := packingRecords (k := 1) B T F pack
  let M := D.pooledMatching B.good sat
  obtain ⟨opt,red⟩ := D.pooled_sewn_stock M cl (B.crossings dual D) D.priced_complete dual
    (portWitness B dual) (B.links dual D cl) sat B.complete nd B.core
  exact ⟨_,opt,fun e he => by simpa only [B.one,Nat.cast_one,one_mul] using red e ((B.marked_iff e).mpr he)⟩

end BalancedCut

/-- Lemma 6.4. On the frozen cut, realizing the shares is equivalent to local
packings. For any positive denominator the same reconstructed original stock
has the prescribed red loads and the same grid as its local inputs. -/
theorem cut_shares_and_grid {n m : ℕ} (B : Instance n m) (dual : PinnedDuality B.G)
    {fallback : Terminal n m} (T : (U : Component B.G B.c) → BalancedCut.Block B.balanced U fallback)
    (nd : NoSleeves.NoDirect B.c) (x : Fin B.G.nE → ℝ) :
    ((∃ S : Stock B.G, Optimal B.G B.c S ∧ ∀ e ∈ B.cut,
      tagColorLoad S e (fun r => terminalBlue r.src) false = x e) ↔
      ∀ U, ∃ F : Stock (T U).graph, (T U).PhysicalPacking x F) ∧
    ∀ k : ℕ, 0 < k →
      (∀ U, ∃ F : Stock (T U).graph, (T U).PhysicalPacking x F ∧ OnGrid k F) →
      ∃ S : Stock B.G, Optimal B.G B.c S ∧ OnGrid k S ∧ ∀ e ∈ B.cut,
        tagColorLoad S e (fun r => terminalBlue r.src) false = x e := by
  refine ⟨⟨?_,B.balanced.real_stock_of_packings dual T nd⟩,fun k hk => B.balanced.grid_stock_of_packings dual T hk nd⟩
  rintro ⟨S,opt,red⟩ U
  exact (T U).packing_of_half dual x (fun e he => (red e he).symm.trans (B.frozen.2.1 S opt e he).1)

end Multiflow.DoubleClique.Island.Frozen
