import Multiflow.Existence.Reassembly.DoubleCliqueRecoveredEdgeBudget
import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalBankRecords
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueRoutedStocks

/-! Global physical edge accounting: a sleeve is shared by two disjoint
components and is counted once. Other edges have at most one contributing
component. A positive-price edge is saturated in this accounting. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island
open scoped Classical
open private CoreWalk.positive_edge_free from Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryAssembly
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)

noncomputable def physicalBill (sleeve : Fin G.nE → Bool) (e : Fin G.nE) : ℝ :=
  (∑ U, (D.copyUse U (e,false) + D.copyUse U (e,true))) / (if sleeve e then 2 else 1)

private theorem copy_nonneg {sleeve x} (sat : D.Saturated sleeve x) (U : Component G c) (z : Copies G) :
    0 ≤ D.copyUse U z := by
  unfold copyUse
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (sat.nonnegative U _ (List.get_mem _ i)) (by norm_num)))

private theorem away {sleeve x} (sat : D.Saturated sleeve x) (U : Component G c) (e : Fin G.nE)
    (a : (G.edge e).1 ∉ U.val) (b : (G.edge e).2 ∉ U.val) :
    D.copyUse U (e,false) + D.copyUse U (e,true) = 0 := by
  exact le_antisymm (by simpa [a,b] using D.recovered_edge_budget sat U e)
    (add_nonneg (D.copy_nonneg sat U _) (D.copy_nonneg sat U _))

private noncomputable def home (v : Fin G.nV) (o : Ordinary G v) : Component G c :=
  ⟨zeroComponent G c v,v,o,rfl⟩

private theorem equals_home (U : Component G c) {v} (h : v ∈ U.val) (o : Ordinary G v) :
    U = home (c := c) v o := by
  apply Subtype.ext
  obtain ⟨w,_,hw⟩ := U.property
  rw [hw] at h ⊢
  exact (zeroComponent_eq_of_mem h).symm

private theorem arm_full {sleeve x} (sat : D.Saturated sleeve x) {u v} (e : Fin G.nE)
    (adj : G.Joins e u v) (o : Ordinary G u) (out : v ∉ zeroComponent G c u) :
    D.copyUse (home u o) (e,false) + D.copyUse (home u o) (e,true) = c e := by
  let a : Arm G (home (c := c) u o).val := ⟨e,false,⟨u,zeroComponent_self G c o⟩,v,out,adj⟩
  exact D.recovered_boundary_full sat (home u o) a

/-- Global budget and exact payment, including zero-capacity edges.
Completeness of the sleeve mask is only needed on live ordinary edges. -/
theorem physical_budget {sleeve x} (sat : D.Saturated sleeve x)
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e)
    (mark : ∀ e, 0 < c e → IsOrdinaryEdge G e → 0 < cutLength c e → sleeve e = true)
    (nd : NoSleeves.NoDirect c) (e : Fin G.nE) :
    D.physicalBill sleeve e ≤ c e ∧ (0 < cutLength c e → D.physicalBill sleeve e = c e) := by
  classical
  let A (U : Component G c) := D.copyUse U (e,false) + D.copyUse U (e,true)
  let u := (G.edge e).1
  let v := (G.edge e).2
  have adj : G.Joins e u v := Or.inl rfl
  have outside (U) (a : u ∉ U.val) (b : v ∉ U.val) : A U = 0 := D.away sat U e a b
  by_cases dead : c e = 0
  · have z (U) : A U = 0 := by
      have h := D.recovered_edge_budget sat U e
      simp [dead] at h
      exact le_antisymm h (add_nonneg (D.copy_nonneg sat U _) (D.copy_nonneg sat U _))
    change ((∑ U, A U) / _ ≤ _) ∧ _
    simp only [physicalBill,← show (fun U => A U) = (fun U => D.copyUse U (e,false) + D.copyUse U (e,true)) from rfl,
      z,Finset.sum_const_zero,zero_div,dead,Nat.cast_zero,le_refl,implies_true,and_self]
  have pos : 0 < c e := Nat.pos_of_ne_zero dead
  by_cases m : sleeve e = true
  · obtain ⟨⟨ou,ov⟩,hp⟩ := good e m
    let U := home (c := c) u ou
    let V := home (c := c) v ov
    have sep := positive_edge_components_disjoint G c e hp
    have vu : v ∉ U.val := fun h => Finset.disjoint_left.mp sep h (zeroComponent_self G c ov)
    have uv : u ∉ V.val := fun h => Finset.disjoint_left.mp sep (zeroComponent_self G c ou) h
    have ne : U ≠ V := fun h => vu (h ▸ zeroComponent_self G c ov)
    have au : A U = c e := D.arm_full sat e adj ou vu
    have av : A V = c e := D.arm_full sat e adj.symm ov uv
    have evaluate (W : Component G c) : A W =
        (if W = U then (c e : ℝ) else 0) + (if W = V then (c e : ℝ) else 0) := by
      by_cases l : W = U
      · subst W; simpa [ne] using au
      by_cases r : W = V
      · subst W; simpa [ne.symm] using av
      simpa [l,r] using outside W (fun h => l (equals_home W h ou)) (fun h => r (equals_home W h ov))
    have exactBill : D.physicalBill sleeve e = c e := by
      change (∑ W, A W) / _ = _
      simp [evaluate,Finset.sum_add_distrib,m]
      <;> ring
    exact ⟨exactBill.le,fun _ => exactBill⟩
  have single (a b : Fin G.nV) (adj' : G.Joins e a b) (oa : Ordinary G a)
      (swap : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
      D.physicalBill sleeve e ≤ c e ∧ (0 < cutLength c e → D.physicalBill sleeve e = c e) := by
    let U := home (c := c) a oa
    have incl (W : Component G c) (hb : b ∈ W.val) : W = U := by
      have ob : Ordinary G b := zeroComponent_ordinary G c ((baseVertex_eq W).le hb)
      have ordinary : IsOrdinaryEdge G e := by
        rcases adj' with h|h
        · rw [IsOrdinaryEdge,h]; exact ⟨oa,ob⟩
        · rw [IsOrdinaryEdge,h]; exact ⟨ob,oa⟩
      have z := Nat.eq_zero_of_not_pos (fun h => m (mark e pos ordinary h))
      have mem : b ∈ U.val := (mem_zeroComponent G c).mpr (.step (.start oa) e adj' z ob)
      exact (equals_home W hb ob).trans (equals_home U mem ob).symm
    have vanish (W : Component G c) (ne : W ≠ U) : A W = 0 := by
      have L : a ∉ W.val := fun h => ne (equals_home W h oa)
      have R : b ∉ W.val := fun h => ne (incl W h)
      rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact outside W L R
      · exact outside W R L
    have eq : D.physicalBill sleeve e = A U := by
      unfold physicalBill
      rw [if_neg m, div_one]
      exact Finset.sum_eq_single U (fun W _ ne => vanish W ne) (by simp)
    rw [eq]
    have touch : u ∈ U.val ∨ v ∈ U.val := by
      rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (zeroComponent_self G c oa)
      · exact Or.inr (zeroComponent_self G c oa)
    refine ⟨by simpa [u,v,touch] using D.recovered_edge_budget sat U e,?_⟩
    intro hp
    apply D.arm_full sat e adj' oa
    intro hv
    have ia : a ∈ U.val := zeroComponent_self G c oa
    have inside : u ∈ U.val ∧ v ∈ U.val := by
      rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨ia,hv⟩
      · exact ⟨hv,ia⟩
    exact hp.ne' (zero_of_internal_edge G c a e inside.1 inside.2)
  by_cases ou : Ordinary G u
  · exact single u v adj ou (Or.inl ⟨rfl,rfl⟩)
  by_cases ov : Ordinary G v
  · exact single v u adj.symm ov (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨s,hs⟩ : ∃ s, u = G.terminal s := by
    by_contra! h; exact ou h
  obtain ⟨t,ht⟩ : ∃ t, v = G.terminal t := by
    by_contra! h; exact ov h
  rw [hs,ht] at adj
  exact (dead (nd e s t adj)).elim

noncomputable def physicalCopyBill (sleeve : Fin G.nE → Bool) (z : Copies G) : ℝ :=
  (∑ U, D.copyUse U z) / (if sleeve z.1 then 2 else 1)

theorem physicalBill_split (sleeve : Fin G.nE → Bool) (e : Fin G.nE) :
    D.physicalBill sleeve e = D.physicalCopyBill sleeve (e,false) + D.physicalCopyBill sleeve (e,true) := by
  simp [physicalBill,physicalCopyBill,Finset.sum_add_distrib,add_div]

theorem paid_copy {sleeve x} (sat : D.Saturated sleeve x)
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e)
    (k : Key (G := G) sleeve) :
    D.physicalCopyBill sleeve k.val = amount (c := c) sleeve x k := by
  classical
  let U := region sleeve good k false
  let V := region sleeve good k true
  have neq : U ≠ V := by
    intro eq
    have h := inside sleeve good k false
    have hu : endpoint k.val.1 false ∈ U.val := h
    have hv : endpoint k.val.1 false ∈ V.val := by rwa [← eq]
    exact Finset.disjoint_left.mp (separate sleeve good k) h hv
  have atSide (s : Bool) : D.copyUse (region sleeve good k s) k.val = amount (c := c) sleeve x k := by
    let A := canonicalArm sleeve good k s
    let R := region sleeve good k s
    have bound : ¬ ((G.edge A.edge).1 ∈ R.val ∧ (G.edge A.edge).2 ∈ R.val) := by
      intro both
      rcases A.joins with h|h
      · exact A.exterior (by simpa only [h] using both.2)
      · exact A.exterior (by simpa only [h] using both.1)
    have total := stockEnd_share (label := D.label R) c sleeve x (D.stock R) A k.property (sat.cap R) (sat.roots R)
    have loads := (stockEnd_sum (D.stock R) A.key bound).symm.trans total
    change load (D.stock R) (copyId G k.val) = 2 * (c k.val.1 : ℝ) *
      (if k.val.2 then x k.val.1 else 1 - x k.val.1) at loads
    rw [D.copyUse_eq]
    change load (D.stock R) (copyId G k.val) / 2 = _
    rw [loads]
    unfold amount
    ring
  have eval (W : Component G c) : D.copyUse W k.val =
      (if W = U then amount (c := c) sleeve x k else 0) +
      (if W = V then amount (c := c) sleeve x k else 0) := by
    by_cases l : W = U
    · subst W; simpa [neq] using atSide false
    by_cases r : W = V
    · subst W; simpa [neq.symm] using atSide true
    simp only [l,r,if_false,add_zero]
    have ord := (good _ k.property).1
    have z := D.away sat W k.val.1 (fun h => l (equals_home W h ord.1)) (fun h => r (equals_home W h ord.2))
    obtain ⟨⟨e,b⟩,marked⟩ := k
    have h₁ := D.copy_nonneg sat W (e,false)
    have h₂ := D.copy_nonneg sat W (e,true)
    cases b <;> dsimp only at z ⊢ <;> linarith
  unfold physicalCopyBill
  simp_rw [eval]
  rw [Finset.sum_add_distrib,if_pos k.property]
  simp

/-- The contribution of a native route record at original weight. Internal
steps have no duplicated incidence. A marked sleeve arm contributes one
half of the edge fee, an unmarked terminal arm contributes it all. -/
noncomputable def armFee (sleeve : Fin G.nE → Bool) (fee : Fin G.nE → ℝ) {U : Finset (Fin G.nV)}
    (a : Arm G U) : ℝ := fee a.edge / (if sleeve a.edge then 2 else 1)

noncomputable def recordFee (sleeve : Fin G.nE → Bool) (fee : Fin G.nE → ℕ) (r : D.Record) : ℝ :=
  let P := D.islandSegment r
  (P.core.original.price fee : ℝ) + armFee sleeve (fun e => (fee e : ℝ)) P.first +
    armFee sleeve (fun e => (fee e : ℝ)) P.last

private theorem count_edge (xs : List (Copies G)) (e : Fin G.nE) :
    (xs.map (fun z => if z.1 = e then 1 else 0)).sum =
      xs.count (e,false) + xs.count (e,true) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨f,b⟩ := z
    by_cases h : f = e
    · subst f; cases b <;> simp [List.count_cons,ih] <;> omega
    · cases b <;> simp [h,List.count_cons,ih,Ne.symm h]

private theorem transported_keys {U V : Finset (Fin G.nV)} (h : U = V) (P : Segment G U) :
    P.keys = (h ▸ P : Segment G V).keys := by subst V; rfl

private theorem core_count {U : Finset (Fin G.nV)} (P : Segment G U) (e : Fin G.nE) :
    P.keys.count (e,false) + P.keys.count (e,true) =
      P.core.original.price (fun f => if f = e then 1 else 0) +
        (if P.first.edge = e then 1 else 0) + (if P.last.edge = e then 1 else 0) := by
  rw [← count_edge, P.core.price_original]
  simp only [Segment.keys,List.map_cons,List.map_append,List.map_singleton,List.sum_cons,List.sum_append,
    List.sum_singleton,Arm.key,List.map_nil,List.sum_nil]
  omega

private theorem fee_split {E : Type} [DecidableEq E] (mask : E → Bool) (e a b : E)
    (mass : ℝ) (price : ℕ) (zero : mask e = true → price = 0) :
    ((↑(price + (if a = e then 1 else 0) + (if b = e then 1 else 0)) : ℝ) * mass) /
      (if mask e then 2 else 1) =
      mass * (price + ((if a = e then 1 else 0) : ℕ) / (if mask a then 2 else 1 : ℝ) +
        ((if b = e then 1 else 0) : ℕ) / (if mask b then 2 else 1 : ℝ)) := by
  cases h : mask e <;> by_cases l : a = e <;> by_cases r : b = e <;>
    simp [h,l,r,zero] <;> ring

/-- Restate the edge budget on the actual recovered records. -/
theorem physicalBill_records {sleeve : Fin G.nE → Bool}
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e) (e : Fin G.nE) :
    D.physicalBill sleeve e = ∑ r : D.Record,
      D.recordMass r * D.recordFee sleeve (fun f => if f = e then 1 else 0) r := by
  classical
  unfold physicalBill
  rw [Finset.sum_div, Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro U
  unfold copyUse
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Fintype.sum_congr
  intro i
  let r : D.Record := ⟨U,i⟩
  let P := D.islandSegment r
  have keys : (D.nativeSegment r).keys = P.keys := transported_keys (baseVertex_eq r.1) _
  change (((D.nativeSegment r).keys.count (e,false) : ℝ) * D.recordMass r +
    ((D.nativeSegment r).keys.count (e,true) : ℝ) * D.recordMass r) / _ = _
  rw [keys]
  change _ = D.recordMass r * ((P.core.original.price _ : ℝ) + armFee _ _ P.first + armFee _ _ P.last)
  rw [← add_mul,← Nat.cast_add,core_count]
  exact fee_split sleeve e P.first.edge P.last.edge _ _ (fun hm => CoreWalk.positive_edge_free P.core (good e hm).2)

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
