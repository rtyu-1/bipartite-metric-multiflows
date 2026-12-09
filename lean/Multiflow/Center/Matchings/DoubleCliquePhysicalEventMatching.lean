import Multiflow.Center.Matchings.DoubleCliquePhysicalEvents

/-! Simultaneously match all indexed original sleeve events, with a single
matrix conserving the mass of every actual endpoint in both directions. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  (sleeve : Fin G.nE → Bool) (x : Fin G.nE → ℝ)

structure Saturated : Prop where
  nonnegative (U : Component G c) : ∀ a ∈ D.stock U, 0 ≤ a.2
  cap (U : Component G c) (i) :
    load (D.stock U) i ≤ shareCap G c U.val (D.label U) sleeve x i
  roots (U : Component G c) (t) :
    ∑ i ∈ Finset.univ.filter (fun i => physicalStub G U.val (D.label U) i = some t), load (D.stock U) i =
      ∑ i ∈ Finset.univ.filter (fun i => physicalStub G U.val (D.label U) i = some t),
        shareCap G c U.val (D.label U) sleeve x i

variable (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e)

noncomputable def amount (k : Key (G := G) sleeve) : ℝ := c k.val.1 * (if k.val.2 then x k.val.1 else 1 - x k.val.1)

theorem fiber_mass (sat : D.Saturated sleeve x) (k : Key (G := G) sleeve) (s : Bool) :
    (∑ a : D.Fiber sleeve good k s, D.mass (D.forget sleeve good ⟨k,a⟩)) =
      amount (c := c) sleeve x k := by
  let R := region sleeve good k s
  let arm := canonicalArm sleeve good k s
  have exactMass := stockEnd_share c sleeve x (D.stock R) arm k.property (sat.cap R) (sat.roots R)
  change (∑ i : StockEnd (D.stock R) arm.key, i.mass / 2) = _
  rw [← Finset.sum_div,exactMass]
  unfold amount
  change 2 * (c k.val.1 : ℝ) * (if k.val.2 then x k.val.1 else 1 - x k.val.1) / 2 =
    (c k.val.1 : ℝ) * (if k.val.2 then x k.val.1 else 1 - x k.val.1)
  ring

theorem side_mass (sat : D.Saturated sleeve x) (k : Key (G := G) sleeve) (s : Bool) :
    Sewing.bankMass (fun a : D.Side sleeve good s => a.1) (fun a => D.mass (D.forget sleeve good a)) k =
      amount (c := c) sleeve x k := by
  classical
  unfold Sewing.bankMass
  rw [Fintype.sum_sigma]
  have one (j : Key (G := G) sleeve) :
      (∑ a : D.Fiber sleeve good j s, if j = k then D.mass (D.forget sleeve good ⟨j,a⟩) else 0) =
        if j = k then amount (c := c) sleeve x k else 0 := by
    by_cases eq : j = k
    · subst j; simpa using D.fiber_mass sleeve x good sat k s
    · simp [eq]
  simp_rw [one]
  simp

structure SleeveMatching where
  w : D.Side sleeve good false → D.Side sleeve good true → ℝ
  nonneg a b : 0 ≤ w a b
  row a : ∑ b, w a b = D.mass (D.forget sleeve good a)
  column b : ∑ a, w a b = D.mass (D.forget sleeve good b)
  supported a b : a.1 ≠ b.1 → w a b = 0
  perCopy (k : Key (G := G) sleeve) :
    ∑ a : D.Fiber sleeve good k false, ∑ b, w ⟨k,a⟩ b = amount (c := c) sleeve x k

/-- Every individual event has its own row or column. A single transport
matrix realizes all physical sleeves and both color totals simultaneously. -/
noncomputable def matchAll (sat : D.Saturated sleeve x) : D.SleeveMatching sleeve x good := by
  classical
  have nn {s : Bool} (a : D.Side sleeve good s) : 0 ≤ D.mass (D.forget sleeve good a) :=
    div_nonneg (sat.nonnegative _ _ (List.get_mem _ a.2.1)) (by norm_num)
  have balanced (k : Key (G := G) sleeve) :=
    (D.side_mass sleeve x good sat k false).trans (D.side_mass sleeve x good sat k true).symm
  choose w nnw row col support using Sewing.real_coupling _ _ _ _
    (fun a : D.Side sleeve good false => nn a) (fun b : D.Side sleeve good true => nn b) balanced
  exact ⟨w,nnw,row,col,support,fun k => by simp_rw [row]; exact D.fiber_mass sleeve x good sat k false⟩

theorem SleeveMatching.physical (M : D.SleeveMatching sleeve x good)
    (a : D.Side sleeve good false) (b : D.Side sleeve good true) (nz : M.w a b ≠ 0) :
    let u := D.port (D.forget sleeve good a)
    let v := D.port (D.forget sleeve good b)
    u.key = v.key ∧ u.outside = v.gate.val ∧ v.outside = u.gate.val := by
  let u := D.port (D.forget sleeve good a)
  let v := D.port (D.forget sleeve good b)
  have equal : a.1 = b.1 := by_contra fun ne => nz (M.supported a b ne)
  have keys : u.key = v.key :=
    (D.forget_key sleeve good a).trans ((congrArg Subtype.val equal).trans (D.forget_key sleeve good b).symm)
  have disjoint : Disjoint (region sleeve good a.1 false).val (region sleeve good b.1 true).val := by
    rw [← equal]
    exact separate sleeve good a.1
  exact ⟨keys,u.opposite v disjoint keys⟩

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
