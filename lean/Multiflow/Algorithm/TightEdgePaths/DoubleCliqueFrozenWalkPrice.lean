import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReady

/-! A signed amount at each actual endpoint expresses the cut price of
a paid edge as the sum of its two endpoint amounts. A private terminal
contributes one additional copy of the scale. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open CutParity CutParity.Recovery LocalStocks PortGeometry
open private good crossings from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
open private exits from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReady
open private physical_dictionary from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPorts

def credit {T : Type} (N : ℕ) (d : T → ℕ) : Option (PortRole T) → ℝ
  | some (.toward s) => (d s : ℝ) - N
  | some (.away s) => (N : ℝ) - d s
  | _ => 0

theorem sleeve_credit {T : Type} {N L : ℕ} {du dv : T → ℕ} {x y}
    (h : SleeveEnds L N du dv x y) :
    credit N du x + credit N dv y = L := by
  cases h with
  | outward s eq => simp [credit,eq]
  | inward s eq => simp [credit,eq]
  | seam s t _ eq =>
    have h : (du s : ℝ) + L + dv t = 2*N := by exact_mod_cast eq
    simp only [credit]; linarith
  | toGate s eq =>
    have h : (du s : ℝ) + L = N := by exact_mod_cast eq
    simp only [credit]; linarith
  | fromGate t eq =>
    have h : (dv t : ℝ) + L = N := by exact_mod_cast eq
    simp only [credit]; linarith

theorem terminal_credit {T : Type} {N L : ℕ} {d : T → ℕ} {t x}
    (h : TerminalArmEnds t L N d x) : credit N d x + N = L := by
  cases h with
  | inward eq => simp [credit,eq]
  | gate eq => simp [credit,eq]
  | seam s _ eq =>
    have hh : (d s : ℝ) + L = 2*N := by exact_mod_cast eq
    simp only [credit]; linarith

variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)
noncomputable abbrev nativeArm (p : End a) := D.port (recordEnds B D index p)
noncomputable abbrev portRole (p : End a) :=
  let z := nativeArm B D index p
  z.role B.c z.blue
noncomputable abbrev portHeight (p : End a) (s : Terminal n m) :=
  rootHeight B.c s (nativeArm B D index p).gate.val
noncomputable abbrev portCredit (p : End a) :=
  credit (cutScale B.G B.c) (portHeight B D index p) (portRole B D index p)

variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))
include atom sat

theorem mate_free_iff (p : End a) :
    (physicalInput B D index).mate p = none ↔ pricedSleeve B.c (nativeArm B D index p).edge = false := by
  let A := physicalInput B D index
  let u := nativeArm B D index p
  cases mark : pricedSleeve B.c u.edge with
  | false =>
    have id := physical_id B D index p
    have clear := (physical_dictionary B D index u.key).2.trans mark
    simp [Input.mate,id,clear,u,nativeArm] at *
  | true =>
    obtain ⟨e,q,h,_⟩ := exits B D index atom sat p mark
    simp [h]

theorem matched_arms {p q : End a} {e : Fin B.G.nE}
    (read : (physicalInput B D index).mate p = some (e,q)) :
    let u := nativeArm B D index p
    let v := nativeArm B D index q
    u.edge = e ∧ u.key = v.key ∧ u.outside = v.gate.val ∧ v.outside = u.gate.val := by
  let E := recordEnds B D index
  let A := physicalInput B D index
  have marked : pricedSleeve B.c (D.port (E p)).edge = true := by
    cases h : pricedSleeve B.c (D.port (E p)).edge with
    | true => rfl
    | false => exact False.elim (by have eq := (mate_free_iff B D index atom sat p).2 h; rw [read] at eq; contradiction)
  let s := D.sideOf (E p)
  obtain ⟨⟨k,x⟩,hx,_⟩ := D.recover_side (pricedSleeve B.c) (good B) (E p) marked s (D.sideOf_gate (E p))
  obtain ⟨y,_⟩ := Fintype.card_eq_one_iff.mp (fiber_card_one B D atom sat k (!s))
  let w {t} (z : D.Fiber (pricedSleeve B.c) (good B) k t) := D.forget (pricedSleeve B.c) (good B) ⟨k,z⟩
  have pe : p = E.symm (w x) := E.eq_symm_apply.mpr hx.symm
  have found := physical_mate B D index atom sat k s x y
  change (physicalInput B D index).mate (E.symm (w x)) = some (k.val.1,E.symm (w y)) at found
  rw [← pe,read] at found
  obtain ⟨edge,qe⟩ := Prod.mk.inj (Option.some.inj found)
  have ep : E p = w x := hx.symm
  have eq : E q = w y := E.eq_symm_apply.mp qe
  have key : (D.port (w x)).key = (D.port (w y)).key :=
    (D.forget_key (pricedSleeve B.c) (good B) ⟨k,x⟩).trans (D.forget_key (pricedSleeve B.c) (good B) ⟨k,y⟩).symm
  have sep : Disjoint (region (pricedSleeve B.c) (good B) k s).val
      (region (pricedSleeve B.c) (good B) k (!s)).val := by
    cases s <;> first | exact separate _ _ _ | exact (separate _ _ _).symm
  have ends := (D.port (w x)).opposite (D.port (w y)) sep key
  change (D.port (E p)).edge = e ∧ (D.port (E p)).key = (D.port (E q)).key ∧
    (D.port (E p)).outside = (D.port (E q)).gate.val ∧ (D.port (E q)).outside = (D.port (E p)).gate.val
  rw [ep,eq]
  exact ⟨(congrArg Prod.fst (D.forget_key _ _ ⟨k,x⟩)).trans edge.symm,key,ends.1,ends.2⟩

theorem matched_roles (dual : PinnedDuality B.G) {p q : End a} {e}
    (read : (physicalInput B D index).mate p = some (e,q)) :
    (nativeArm B D index p).blue = (nativeArm B D index q).blue ∧
    SleeveEnds (cutLength B.c e) (cutScale B.G B.c) (portHeight B D index p) (portHeight B D index q)
      (portRole B D index p) (portRole B D index q) := by
  let u := nativeArm B D index p
  let v := nativeArm B D index q
  have marked : pricedSleeve B.c u.edge = true := by
    cases h : pricedSleeve B.c u.edge with
    | true => rfl
    | false => exact False.elim (by have eq := (mate_free_iff B D index atom sat p).2 h; rw [read] at eq; contradiction)
  obtain ⟨edge,key,x,y⟩ := matched_arms B D index atom sat read
  have ee : u.edge = v.edge := congrArg Prod.fst key
  have ordinary := (good B _ marked).1
  have col : u.blue = v.blue := by
    rw [u.blue_on_sleeve ordinary,v.blue_on_sleeve (ee ▸ ordinary),show u.bit = v.bit from congrArg Prod.snd key]
  obtain ⟨s,t,cross⟩ := crossings B dual D ⟨recordEnds B D index p,marked⟩
  have law := cross.sleeveEnds
  change SleeveEnds (cutLength B.c u.edge) _ (fun r => rootHeight B.c r u.gate.val)
    (fun r => rootHeight B.c r u.outside) (role B.c u.blue u.gate.val u.outside)
    (role B.c u.blue u.outside u.gate.val) at law
  refine ⟨col,?_⟩
  change SleeveEnds (cutLength B.c e) _ (fun r => rootHeight B.c r u.gate.val)
    (fun r => rootHeight B.c r v.gate.val) (role B.c u.blue u.gate.val u.outside)
    (role B.c v.blue v.gate.val v.outside)
  rw [← edge,← col,← x,y]
  exact law

theorem free_roles (dual : PinnedDuality B.G) {p : End a} {t : Terminal n m}
    (free : (physicalInput B D index).mate p = none)
    (root : (physicalInput B D index).gate p = B.G.terminal t) :
    (nativeArm B D index p).blue = terminalBlue t ∧
    TerminalArmEnds t (cutLength B.c (nativeArm B D index p).edge) (cutScale B.G B.c)
      (portHeight B D index p) (portRole B D index p) := by
  let v := recordEnds B D index p
  let u := D.port v
  have unmarked := (mate_free_iff B D index atom sat p).1 free
  change pricedSleeve B.c u.edge = false at unmarked
  change (if pricedSleeve B.c u.edge then _ else u.outside) = _ at root
  simp only [unmarked,Bool.false_eq_true,if_false] at root
  have endpt := (D.port_map v (fun _ arm => arm.outside)).trans root
  have h := (D.liftedPort v).terminal_cases dual (portWitness B dual _) endpt
  rw [D.port_map v (fun _ arm => arm.edge), D.port_map v (fun _ arm => arm.role B.c arm.blue)] at h
  have hg := (baseVertex_eq v.1).le u.gate.property
  change u.blue = terminalBlue t ∧ TerminalArmEnds t _ _ (fun r => rootHeight B.c r u.gate.val) _
  refine ⟨by simp [Arm.blue,root,actualColor_terminal],?_⟩
  simpa only [show (fun r => rootHeight B.c r u.gate.val) = (fun r => rootHeight B.c r (baseVertex v.1)) from
    funext (fun r => height_on_island B.c hg r)] using h

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
