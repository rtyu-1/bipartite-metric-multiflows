import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmSpectrum

/-! A corner changes only the three ordinary edges of a single-arm star.
Their capacities are one half at the retained ports and zero elsewhere.
The exterior minima test these changes on the original graph. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
open Finset
open scoped Classical
open private other port_inj filled from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private noncomputable def cornerCapacity (D : FourFork B.G B.c v) (keep : Fin 3 → Bool)
    (e : Fin B.G.nE) : ℝ :=
  if h : ∃ i, D.arm (port i) = e then (if keep h.choose then 1/2 else 0) else B.c e

private theorem at_port (keep : Fin 3 → Bool) (i : Fin 3) :
    cornerCapacity D keep (D.arm (port i)) = if keep i then 1/2 else 0 := by
  have h : ∃ j, D.arm (port j) = D.arm (port i) := ⟨i,rfl⟩
  rw [cornerCapacity,dif_pos h,port_inj (D.arm.injective h.choose_spec)]

private theorem at_root (keep : Fin 3 → Bool) : cornerCapacity D keep (D.arm (0,false)) = 1 := by
  have h : ¬ ∃ i, D.arm (port i) = D.arm (0,false) :=
    fun ⟨i,eq⟩ => other i (D.arm.injective eq)
  rw [cornerCapacity,dif_neg h,B.one,Nat.cast_one]

private theorem capacity_bounds (keep : Fin 3 → Bool) (e : Fin B.G.nE) :
    0 ≤ cornerCapacity D keep e ∧ cornerCapacity D keep e ≤ (B.c e : ℝ) := by
  by_cases h : ∃ i, D.arm (port i) = e
  · obtain ⟨i,rfl⟩ := h
    rw [at_port,B.one]; cases keep i <;> norm_num
  · rw [cornerCapacity,dif_neg h]
    exact ⟨Nat.cast_nonneg _,le_rfl⟩

private theorem price_account (S : SingleArm D s) (keep : Fin 3 → Bool) (f : Pinned B.G) :
    4 * (∑ e, lengthOf f.val e * cornerCapacity D keep e) = 4*D.exteriorScore f +
      (2*(siteDist (f.val v) (natural s) : ℝ) +
        ∑ i, if keep i then (siteDist (f.val v) (f.val (D.neighbor (port i))) : ℝ) else 0) := by
  classical
  rw [← sum_sdiff (f := fun e => lengthOf f.val e * cornerCapacity D keep e)
    (subset_univ D.armSet),mul_add]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro e he
    have h : ¬ ∃ i, D.arm (port i) = e := fun ⟨i,eq⟩ =>
      (mem_sdiff.mp he).2 (eq ▸ D.mem_armSet _)
    rw [cornerCapacity,dif_neg h]
  · rw [FourFork.armSet,sum_map]
    change 4*(∑ p : FourPorts, lengthOf f.val (D.arm p) * cornerCapacity D keep (D.arm p)) = _
    rw [Fintype.sum_prod_type,Fin.sum_univ_two]
    simp only [Fintype.sum_bool]
    change 4*((lengthOf f.val (D.arm (port 0)) * cornerCapacity D keep (D.arm (port 0)) +
      lengthOf f.val (D.arm (0,false)) * cornerCapacity D keep (D.arm (0,false))) +
      (lengthOf f.val (D.arm (port 2)) * cornerCapacity D keep (D.arm (port 2)) +
      lengthOf f.val (D.arm (port 1)) * cornerCapacity D keep (D.arm (port 1)))) = _
    simp only [at_root,at_port,D.length_arm,S.root,f.property,Fin.sum_univ_three]
    cases keep 0 <;> cases keep 1 <;> cases keep 2 <;> simp <;> ring

/-- One feasible stock reaches the original terminal ceiling and simultaneously
obeys every indicated half-capacity or deleted edge. -/
theorem half_corner_stock (S : SingleArm D s) (dual : PinnedDuality B.G)
    (keep : Fin 3 → Bool) (rows : ∀ (U : Row n m) (z : Site n m),
      0 ≤ 2*S.price U + (2*(siteDist z (natural s) : ℤ) +
        ∑ i, if keep i then (siteDist z (U i) : ℤ) else 0)) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ i, load F (D.arm (port i)) ≤ if keep i then 1/2 else 0 := by
  obtain ⟨F,f,nn,cap,eq⟩ := dual (cornerCapacity D keep) (fun e => (capacity_bounds keep e).1)
  have valid : Feasible B.G B.c F := ⟨nn,fun e => (cap e).trans (capacity_bounds keep e).2⟩
  let U := readRow (labels D f)
  have hit (i) : U i = f.val (D.neighbor (port i)) := by fin_cases i <;> rfl
  have row : (0:ℝ) ≤ 2*(S.price U : ℝ) + (2*(siteDist (f.val v) (natural s) : ℝ) +
      ∑ i, if keep i then (siteDist (f.val v) (U i) : ℝ) else 0) := by
    exact_mod_cast rows U (f.val v)
  simp only [hit] at row
  have cost := S.cast_price U
  rw [show S.profileOf U = profile D f from S.recover (profile D f)] at cost
  have low := cost_le D f
  have account := price_account S keep f
  have reaches : terminalCeiling B.G B.c ≤ value F := by
    linarith only [row,cost,low,account,eq]
  refine ⟨F,valid,(ceiling_iff_saturated valid).mp ((value_le_ceiling valid).antisymm reaches),?_⟩
  intro i
  simpa only [at_port] using cap (D.arm (port i))

/-- In a feasible corner, testing an exterior minimizer reinserted at each
possible site gives the same integer rows. -/
theorem half_corner_rows_of_stock (S : SingleArm D s) (keep : Fin 3 → Bool)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ i, load F (D.arm (port i)) ≤ if keep i then 1/2 else 0)
    (U : Row n m) (z : Site n m) :
    0 ≤ 2*S.price U + (2*(siteDist z (natural s) : ℤ) +
      ∑ i, if keep i then (siteDist z (U i) : ℤ) else 0) := by
  let p := minimizingPin D (S.profileOf U)
  let f := D.atSite p z
  have cap (e) : load F e ≤ cornerCapacity D keep e := by
    by_cases h : ∃ i, D.arm (port i) = e
    · obtain ⟨i,rfl⟩ := h
      simpa only [at_port] using caps i
    · simpa only [cornerCapacity,dif_neg h] using valid.2 e
  have paid := realWeakDuality _ (pinned_admissible f.val f.property) F valid.1 _ cap
  rw [(ceiling_iff_saturated valid).mpr sat] at paid
  have label (i) : f.val (D.neighbor (port i)) = U i := by
    have h := congrFun (minimizing_labels D (S.profileOf U)) (port i)
    change p.val (D.neighbor (port i)) = fill s U (port i) at h
    simpa only [f,FourFork.atSite,if_neg (D.away _),filled] using h
  have account := price_account S keep f
  rw [show f.val v = z from D.atSite_here p z] at account
  simp only [label] at account
  have ext : D.exteriorScore f = D.exteriorScore p := D.exterior_unchanged p z
  have price := S.cast_price U
  change (S.price U : ℝ) = 2*D.exteriorScore p - 2*terminalCeiling B.G B.c at price
  exact_mod_cast (show (0:ℝ) ≤ 2*(S.price U : ℝ) + (2*(siteDist z (natural s) : ℝ) +
    ∑ i, if keep i then (siteDist z (U i) : ℝ) else 0) by
    linarith only [account,ext,price,paid])

/-- At least two ordinary ports must be kept. An opposite nomination forces
every port other than its own to be kept, so two opposite nominations force
all three. These are respectively the necessary AAA, AAB and ABB masks. -/
theorem half_corner_necessary_ports (S : SingleArm D s) (W : NaturalArmWitnesses S)
    (keep : Fin 3 → Bool) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ i, load F (D.arm (port i)) ≤ if keep i then 1/2 else 0) :
    (∃ i j, i ≠ j ∧ keep i = true ∧ keep j = true) ∧
    (∀ i, dist s (W.root i) = 1 → ∀ j, j ≠ i → keep j = true) ∧
    ((∃ i j, i ≠ j ∧ dist s (W.root i) = 1 ∧ dist s (W.root j) = 1) →
      ∀ k, keep k = true) := by
  have bound (i : Fin 3) : 4 ≤ ∑ j, if keep j then
      (if i=j then (0:ℤ) else 2*(dist s (W.root i) : ℤ)) else 0 := by
    have h := S.half_corner_rows_of_stock keep F valid sat caps (barrierRow s (W.root i) i) (natural s)
    rw [W.price,natural_self] at h
    have eq (j : Fin 3) : (siteDist (natural s) (barrierRow s (W.root i) i j) : ℤ) =
        (if i=j then 0 else 2*(dist s (W.root i) : ℤ)) := by
      by_cases same : i=j <;> simp [barrierRow,barrier,same,natural_self,natural_distance]
    simp only [eq] at h
    omega
  have another (i : Fin 3) : ∃ j, j ≠ i ∧ keep j = true := by
    by_contra! none
    have zero (j : Fin 3) : (if keep j then
        (if i=j then (0:ℤ) else 2*(dist s (W.root i) : ℤ)) else 0) = 0 := by
      by_cases eq : j=i
      · subst j; simp
      · simp [none j eq]
    have h := bound i
    simp [zero] at h
  have force (i : Fin 3) (opp : dist s (W.root i) = 1) (j : Fin 3) (ji : j ≠ i) : keep j = true := by
    have h := bound i
    rw [opp] at h
    have finite : ∀ (k : Fin 3 → Bool) (a b : Fin 3), b ≠ a →
        ((4:ℤ) ≤ ∑ q, if k q then (if a=q then 0 else 2) else 0) → k b = true := by decide +kernel
    exact finite keep i j ji (by simpa using h)
  obtain ⟨j,_,hj⟩ := another 0
  obtain ⟨k,kj,hk⟩ := another j
  refine ⟨⟨j,k,kj.symm,hj,hk⟩,force,?_⟩
  rintro ⟨i,l,il,oppi,oppl⟩ q
  by_cases qi : q = i
  · exact force l oppl q (qi ▸ il)
  · exact force i oppi q qi

end Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
