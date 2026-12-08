import Multiflow.Algorithm.Bridges.DoubleCliqueGateQuery
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
import Multiflow.Model.Duality.DoubleCliqueWeightedUncrossing

/-! On real inputs with a unique center, the gate tests are performed on
the individual physical shores. The minimizing pins on the two shores
can be assembled independently after the unit bridge has been erased. -/
namespace Multiflow.DoubleClique.Island.GateQuery
open EdgePriceQuery
open private pasted from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
variable {n m : ℕ} {G : Network n m}

/-- Erase one edge without renumbering the remaining physical edges. -/
def erase {k : ℕ} (c : Fin k → ℕ) (e : Fin k) (j : Fin k) : ℕ := if j = e then 0 else c j

variable (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE)
  (w : Fin G.nV) (side : Fin G.nV → Bool)
  (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2)

include nd closed in
/-- Any value attained at the gate by an optimal pin on this shore is
attained by an optimal pin on the whole deleted network, and conversely. -/
theorem tight_on_physical_shore_iff (t : Terminal n m) :
    (∃ f ∈ minimizers G (shoreCapacity G stock e side (side w)), f.val w = natural t) ↔
    ∃ f ∈ minimizers G (erase stock e), f.val w = natural t := by
  classical
  letI : Fintype (Pinned G) := Fintype.ofFinite _
  let c := shoreCapacity G stock e side
  have exists_min (s : Bool) : (minimizers G (c s)).Nonempty := by
    obtain ⟨f, _, hf⟩ := Finset.exists_min_image Finset.univ (pinnedCost (c s))
      (Finset.univ_nonempty_iff.mpr ⟨SaturatedCenter.pin G⟩)
    exact ⟨f,(mem_minimizers _ _).mpr (fun g => hf g (Finset.mem_univ _))⟩
  have add (f g : Pinned G) :
      pinnedCost (c false) f + pinnedCost (c true) g = pinnedCost (erase stock e) (pasted side f g) := by
    unfold pinnedCost dualCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (shore_edge_account stock nd e side closed f g j).2)
  have self (f : Pinned G) : pasted side f f = f := by
    apply Subtype.ext
    funext x
    simp [pasted]
  have pair (f : Pinned G) : pinnedCost (c false) f + pinnedCost (c true) f = pinnedCost (erase stock e) f := by
    simpa only [self] using add f f
  have combine (f g : Pinned G) (fm : f ∈ minimizers G (c false)) (gm : g ∈ minimizers G (c true)) :
      pasted side f g ∈ minimizers G (erase stock e) := by
    apply (mem_minimizers _ _).mpr
    intro h
    rw [← add, ← pair h]
    exact add_le_add ((mem_minimizers _ _).mp fm h) ((mem_minimizers _ _).mp gm h)
  have split (f : Pinned G) (fm : f ∈ minimizers G (erase stock e)) :
      f ∈ minimizers G (c false) ∧ f ∈ minimizers G (c true) := by
    have least := (mem_minimizers _ _).mp fm
    constructor <;> apply (mem_minimizers _ _).mpr <;> intro h
    · have le := least (pasted side h f)
      rw [← pair, ← add] at le
      linarith
    · have le := least (pasted side f h)
      rw [← pair, ← add] at le
      linarith
  change (∃ f ∈ minimizers G (c (side w)), _) ↔ _
  constructor
  · rintro ⟨f,fm,atGate⟩
    cases h : side w
    · obtain ⟨g,gm⟩ := exists_min true
      exact ⟨pasted side f g, combine f g (h ▸ fm) gm, by simpa [pasted,h] using atGate⟩
    · obtain ⟨g,gm⟩ := exists_min false
      exact ⟨pasted side g f, combine g f gm (h ▸ fm), by simpa [pasted,h] using atGate⟩
  · rintro ⟨f,fm,atGate⟩
    obtain ⟨hl,hr⟩ := split f fm
    exact ⟨f, by cases side w <;> assumption, atGate⟩


include nd closed in
/-- Read tight roots of this shore from its own capacities and one
contracted scalar query per terminal. Assumptions refer to the input graph. -/
theorem mem_physical_shore_roots (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (unit : stock e = 1)
    (ord : IsOrdinaryEdge G e) (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (ow : CutParity.Ordinary G w) (oracle : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)
    (correct : ∀ H, ExactValue H (oracle H)) (t : Terminal n m) :
    let c := shoreCapacity G stock e side (side w)
    t ∈ tightRoots G w c (oracle G c) oracle ↔
      ∃ f : Pinned G, f.val w = natural t ∧ pinnedCost (erase stock e) f = terminalCeiling G stock := by
  dsimp only
  rw [mem_tightRoots _ _ ow _ correct, tight_on_physical_shore_iff stock nd e w side closed t]
  have top := NoSleeves.center_cost stock nd (SaturatedCenter.pin G) (fun _ => SaturatedCenter.pin_ordinary)
  have zero : lengthOf (SaturatedCenter.pin G).val e = 0 := by
    simp [lengthOf, SaturatedCenter.pin_ordinary ord.1, SaturatedCenter.pin_ordinary ord.2, siteDist]
  have cent := pinnedCost_restore_unit stock e unit (SaturatedCenter.pin G)
  change pinnedCost (erase stock e) _ + _ = _ at cent
  rw [zero, add_zero, top] at cent
  have lo := erased_price_of_unique stock even nd single e unit ord side across closed
  constructor
  · rintro ⟨f,h,atGate⟩
    exact ⟨f,atGate,(((mem_minimizers _ _).mp h _).trans_eq cent).antisymm (lo f)⟩
  · rintro ⟨f,atGate,he⟩
    exact ⟨f,(mem_minimizers _ _).mpr (fun g => he ▸ lo g),atGate⟩

include nd closed in
/-- Tight pins from opposite shores can be pasted without changing the
deleted optimum. Thus noncentral tight gates must be at least two Γ-steps
apart: restoring a unit bridge has to pay the full positive price gap. -/
theorem tight_gate_distance (v : Fin G.nV) (join : G.Joins e v w) (ov : CutParity.Ordinary G v)
    (ow : CutParity.Ordinary G w) (sep : side v ≠ side w) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (unit : stock e = 1)
    (f g : Pinned G) (hf : pinnedCost (erase stock e) f = terminalCeiling G stock)
    (hg : pinnedCost (erase stock e) g = terminalCeiling G stock) (nz : g.val w ≠ .center) :
    2 ≤ siteDist (f.val v) (g.val w) := by
  have ends : IsOrdinaryEdge G e ∧ side (G.edge e).1 ≠ side (G.edge e).2 := by
    rcases join with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
    · exact ⟨⟨ov,ow⟩,sep⟩
    · exact ⟨⟨ow,ov⟩,sep.symm⟩
  have lower := erased_price_of_unique stock even nd single e unit ends.1 side ends.2 closed
  let c := shoreCapacity G stock e side
  have add (a b : Pinned G) :
      pinnedCost (c false) a + pinnedCost (c true) b = pinnedCost (erase stock e) (pasted side a b) := by
    unfold pinnedCost dualCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (shore_edge_account stock nd e side closed a b j).2)
  have self (a : Pinned G) : pasted side a a = a := by
    apply Subtype.ext; funext x; simp [pasted]
  have ff := add f f
  have gg := add g g
  rw [self,hf] at ff
  rw [self,hg] at gg
  have fg := add f g
  have gf := add g f
  have pasteTight (h : Pinned G) (eq : h = pasted side f g ∨ h = pasted side g f) :
      pinnedCost (erase stock e) h = terminalCeiling G stock := by
    have l := lower (pasted side f g)
    have r := lower (pasted side g f)
    change terminalCeiling G stock ≤ pinnedCost (erase stock e) _ at l r
    rcases eq with rfl | rfl <;> linarith
  obtain ⟨h, ha, hb, hc⟩ : ∃ h : Pinned G, h.val v = f.val v ∧ h.val w = g.val w ∧
      pinnedCost (erase stock e) h = terminalCeiling G stock := by
    cases hv : side v <;> cases hw : side w
    · exact False.elim (sep (hv.trans hw.symm))
    · exact ⟨pasted side f g, by simp [pasted,hv], by simp [pasted,hw], pasteTight _ (.inl rfl)⟩
    · exact ⟨pasted side g f, by simp [pasted,hv], by simp [pasted,hw], pasteTight _ (.inr rfl)⟩
    · exact False.elim (sep (hv.trans hw.symm))
  have ne : h ≠ SaturatedCenter.pin G := fun eq => nz
    (hb ▸ eq ▸ SaturatedCenter.pin_ordinary ow)
  have gap := center_price_gap_of_unique stock even single h ne
  rw [NoSleeves.center_cost stock nd _ (fun _ => SaturatedCenter.pin_ordinary)] at gap
  have rest := pinnedCost_restore_unit stock e unit h
  change pinnedCost (erase stock e) h + _ = _ at rest
  rw [hc,LeafMetric.arm_price join h,ha,hb] at rest
  have result : (2 : ℝ) ≤ (siteDist (f.val v) (g.val w) : ℝ) := by linarith
  exact_mod_cast result

include nd closed in
/-- A single terminal cannot be tight at both ends of the bridge. -/
theorem physical_roots_disjoint (v : Fin G.nV) (join : G.Joins e v w) (ov : CutParity.Ordinary G v)
    (ow : CutParity.Ordinary G w) (sep : side v ≠ side w) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (unit : stock e = 1)
    (t : Terminal n m) (f g : Pinned G) (fv : f.val v = natural t) (gw : g.val w = natural t)
    (hf : pinnedCost (erase stock e) f = terminalCeiling G stock)
    (hg : pinnedCost (erase stock e) g = terminalCeiling G stock) : False := by
  have nz : g.val w ≠ .center := by rw [gw]; cases t <;> simp [natural]
  have d := tight_gate_distance stock nd e w side closed v join ov ow sep even single unit f g hf hg nz
  rw [fv,gw,natural_self] at d
  omega

include nd closed in
/-- Two natural roots of opposite colors cannot both be tight at the
same gate of an actual bridge. Their meet would give a tight midpoint at
distance one from the center of the opposite shore. -/
theorem physical_roots_monochrome (v : Fin G.nV) (join : G.Joins e v w) (ov : CutParity.Ordinary G v)
    (ow : CutParity.Ordinary G w) (sep : side v ≠ side w) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (unit : stock e = 1)
    (a : Fin n) (b : Fin m) (f g : Pinned G) (fw : f.val w = .left a) (gw : g.val w = .right b)
    (hf : pinnedCost (erase stock e) f = terminalCeiling G stock)
    (hg : pinnedCost (erase stock e) g = terminalCeiling G stock) : False := by
  have ends : IsOrdinaryEdge G e ∧ side (G.edge e).1 ≠ side (G.edge e).2 := by
    rcases join with h|h <;> simp only [IsOrdinaryEdge,h,Prod.fst,Prod.snd]
    · exact ⟨⟨ov,ow⟩,sep⟩
    · exact ⟨⟨ow,ov⟩,sep.symm⟩
  have lo := erased_price_of_unique stock even nd single e unit ends.1 side ends.2 closed
  let cap (j : Fin G.nE) : ℝ := (erase stock e j : ℝ)
  have hh := (SitePrice.tight_uncross cap (fun j => Nat.cast_nonneg _) f g (terminalCeiling G stock) lo hf hg).1
  have mw : (SitePrice.pinMeet f g).val w = .midpoint a b := by
    simp [SitePrice.pinMeet,SitePrice.combine,fw,gw,SitePrice.meet]
  let p := SaturatedCenter.pin G
  have center := NoSleeves.center_cost stock nd p (fun _ => SaturatedCenter.pin_ordinary)
  have zero : lengthOf p.val e = 0 := by
    rw [LeafMetric.arm_price join p, SaturatedCenter.pin_ordinary ov, SaturatedCenter.pin_ordinary ow]
    norm_num [siteDist]
  have cent := pinnedCost_restore_unit stock e unit p
  change pinnedCost (erase stock e) p + _ = _ at cent
  rw [zero,add_zero,center] at cent
  have nz : (SitePrice.pinMeet f g).val w ≠ .center := by simp [mw]
  have d := tight_gate_distance stock nd e w side closed v join ov ow sep even single unit p
    (SitePrice.pinMeet f g) cent hh nz
  rw [SaturatedCenter.pin_ordinary ov,mw] at d
  exact (by decide : ¬ 2 ≤ 1) d

end Multiflow.DoubleClique.Island.GateQuery
