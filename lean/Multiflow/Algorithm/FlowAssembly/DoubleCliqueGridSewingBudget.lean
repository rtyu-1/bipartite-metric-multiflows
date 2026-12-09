import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblySewing

/-! Local loads on the original (undoubled) edge capacities. Two route IDs
for an uncut physical edge share one budget; only a cut has separate color loads. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Island
open scoped Classical

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- The two IDs of an uncut edge are interchangeable physical occurrences.
Their sum is bounded once. Boundary edges are saturated once; on the cut
the loads of the two colors are separately prescribed. -/
structure PhysicalLoads (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV))
    (sleeve : Fin G.nE → Bool) (x : Fin G.nE → ℝ) (L : Copies G → ℝ) : Prop where
  capacity (e : Fin G.nE) : L (e,false) + L (e,true) ≤
    if (G.edge e).1 ∈ U ∨ (G.edge e).2 ∈ U then (c e : ℝ) else 0
  boundary (a : Arm G U) : L (a.edge,false) + L (a.edge,true) = c a.edge
  cut (a : Arm G U) (h : sleeve a.edge = true) :
    L a.key = (c a.edge : ℝ) * (if a.bit then x a.edge else 1-x a.edge)

namespace LocalStocks

variable (D : LocalStocks G c) {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}

structure Pooled (D : LocalStocks G c) (sleeve : Fin G.nE → Bool) (x : Fin G.nE → ℝ) : Prop where
  nonnegative (U : Component G c) : ∀ z ∈ D.stock U, 0 ≤ z.2
  loads (U : Component G c) : PhysicalLoads c U.val sleeve x (D.copyUse U)

open private home equals_home from Multiflow.Algorithm.Certificates.DoubleCliqueGlobalBill

private theorem pooled_nonneg (sat : D.Pooled sleeve x) (U : Component G c) (z : Copies G) :
    0 ≤ D.copyUse U z := by
  unfold copyUse
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (sat.nonnegative U _ (List.get_mem _ i)) (by norm_num)))

private theorem pooled_away (sat : D.Pooled sleeve x) (U : Component G c) (e : Fin G.nE)
    (a : (G.edge e).1 ∉ U.val) (b : (G.edge e).2 ∉ U.val) :
    D.copyUse U (e,false) + D.copyUse U (e,true) = 0 :=
  le_antisymm (by simpa [a,b] using (sat.loads U).capacity e)
    (add_nonneg (D.pooled_nonneg sat U _) (D.pooled_nonneg sat U _))

private theorem pooled_full (sat : D.Pooled sleeve x) {u v} (e : Fin G.nE)
    (adj : G.Joins e u v) (o : Ordinary G u) (out : v ∉ zeroComponent G c u) :
    D.copyUse (home u o) (e,false) + D.copyUse (home u o) (e,true) = c e :=
  (sat.loads _).boundary ⟨e,false,⟨u,zeroComponent_self G c o⟩,v,out,adj⟩

/-- Global budget and exact payment, including zero-capacity edges.
Completeness of the sleeve mask is only needed on live ordinary edges. -/
theorem pooled_budget (sat : D.Pooled sleeve x)
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e)
    (mark : ∀ e, 0 < c e → IsOrdinaryEdge G e → 0 < cutLength c e → sleeve e = true)
    (nd : NoSleeves.NoDirect c) (e : Fin G.nE) :
    D.physicalBill sleeve e ≤ c e ∧ (0 < cutLength c e → D.physicalBill sleeve e = c e) := by
  classical
  let A (U : Component G c) := D.copyUse U (e,false) + D.copyUse U (e,true)
  let u := (G.edge e).1
  let v := (G.edge e).2
  have adj : G.Joins e u v := Or.inl rfl
  have outside (U) (a : u ∉ U.val) (b : v ∉ U.val) : A U = 0 := D.pooled_away sat U e a b
  by_cases dead : c e = 0
  · have z (U) : A U = 0 := by
      have h := (sat.loads U).capacity e
      simp [dead] at h
      exact le_antisymm h (add_nonneg (D.pooled_nonneg sat U _) (D.pooled_nonneg sat U _))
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
    have au : A U = c e := D.pooled_full sat e adj ou vu
    have av : A V = c e := D.pooled_full sat e adj.symm ov uv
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
    refine ⟨by simpa [u,v,touch] using (sat.loads U).capacity e,?_⟩
    intro hp
    apply D.pooled_full sat e adj' oa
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

theorem pooled_copy (sat : D.Pooled sleeve x)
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
    exact (sat.loads _).cut (canonicalArm sleeve good k s) k.property
  have eval (W : Component G c) : D.copyUse W k.val =
      (if W = U then amount (c := c) sleeve x k else 0) +
      (if W = V then amount (c := c) sleeve x k else 0) := by
    by_cases l : W = U
    · subst W; simpa [neq] using atSide false
    by_cases r : W = V
    · subst W; simpa [neq.symm] using atSide true
    simp only [l,r,if_false,add_zero]
    have ord := (good _ k.property).1
    have z := D.pooled_away sat W k.val.1 (fun h => l (equals_home W h ord.1)) (fun h => r (equals_home W h ord.2))
    obtain ⟨⟨e,b⟩,marked⟩ := k
    have h₁ := D.pooled_nonneg sat W (e,false)
    have h₂ := D.pooled_nonneg sat W (e,true)
    cases b <;> dsimp only at z ⊢ <;> linarith
  unfold physicalCopyBill
  simp_rw [eval]
  rw [Finset.sum_add_distrib,if_pos k.property]
  simp

theorem pooled_fibers (sat : D.Pooled sleeve x)
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e)
    (key : Key (G := G) sleeve) (s : Bool) :
    (∑ a : D.Fiber sleeve good key s, D.mass (D.forget sleeve good ⟨key,a⟩)) =
      amount (c := c) sleeve x key := by
  let R := region sleeve good key s
  let arm := canonicalArm sleeve good key s
  have bound : ¬ ((G.edge arm.edge).1 ∈ R.val ∧ (G.edge arm.edge).2 ∈ R.val) := by
    intro both
    rcases arm.joins with h|h
    · exact arm.exterior (by simpa only [h] using both.2)
    · exact arm.exterior (by simpa only [h] using both.1)
  change (∑ i : StockEnd (D.stock R) arm.key, i.mass / 2) = _
  rw [← Finset.sum_div,stockEnd_sum (D.stock R) arm.key bound,← D.copyUse_eq]
  exact (sat.loads R).cut arm key.property

theorem pooledSide (sleeve : Fin G.nE → Bool) (x : Fin G.nE → ℝ)
    (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e) (sat : D.Pooled sleeve x) (k : Key (G := G) sleeve) (s : Bool) :
    Sewing.bankMass (fun a : D.Side sleeve good s => a.1) (fun a => D.mass (D.forget sleeve good a)) k =
      amount (c := c) sleeve x k := by
  classical
  unfold Sewing.bankMass
  rw [Fintype.sum_sigma]
  have one (j : Key (G := G) sleeve) :
      (∑ a : D.Fiber sleeve good j s, if j = k then D.mass (D.forget sleeve good ⟨j,a⟩) else 0) =
        if j = k then amount (c := c) sleeve x k else 0 := by
    by_cases eq : j = k
    · subst j; simpa using D.pooled_fibers sat good k s
    · simp [eq]
  simp_rw [one]
  simp

noncomputable def pooledMatching (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e)
    (sat : D.Pooled sleeve x) : D.SleeveMatching sleeve x good := by
  classical
  have nn {s : Bool} (a : D.Side sleeve good s) : 0 ≤ D.mass (D.forget sleeve good a) :=
    div_nonneg (sat.nonnegative _ _ (List.get_mem _ a.2.1)) (by norm_num)
  have balanced (k : Key (G := G) sleeve) :=
    (D.pooledSide sleeve x good sat k false).trans (D.pooledSide sleeve x good sat k true).symm
  choose w nnw row col support using Sewing.real_coupling _ _ _ _
    (fun a : D.Side sleeve good false => nn a) (fun b : D.Side sleeve good true => nn b) balanced
  exact ⟨w,nnw,row,col,support,fun k => by simp_rw [row]; exact D.pooled_fibers sat good k false⟩

end LocalStocks
end Multiflow.DoubleClique.CutParity.Recovery
