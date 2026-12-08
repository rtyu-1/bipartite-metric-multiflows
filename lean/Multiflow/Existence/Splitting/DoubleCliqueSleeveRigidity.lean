import Multiflow.Existence.InternalEdges.DoubleCliqueCutParity
import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
import Multiflow.Existence.InternalEdges.DoubleCliqueLocalTests
import Mathlib.Algebra.BigOperators.Fin

/-! The one-edge majority step for arbitrary double-clique part sizes. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

private def isMid : Site n m → Bool
  | .midpoint _ _ => true
  | _ => false

private theorem site_parity (p q : Site n m) :
    siteDist p q = 2 * (siteDist p q / 2) + if isMid p = isMid q then 0 else 1 := by
  cases p <;> cases q <;> simp [siteDist, isMid, leftPrice, rightPrice] <;>
    (try split_ifs) <;> decide

/-- Every naturally pinned price on an integral inner-Eulerian supply is an
integer in the physical metric units. Odd doubled edge lengths cross exactly
the cut of midpoint-labeled vertices. -/
theorem pinnedCost_integer_of_euler (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (f : Pinned G) : ∃ k : ℕ, pinnedCost c f = (k : ℝ) := by
  classical
  let U := Finset.univ.filter (fun v => isMid (f.val v))
  let d := fun e : Fin G.nE => siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)
  have free : ∀ v ∈ U, ∀ t, v ≠ G.terminal t := by
    intro v hv t he
    subst v
    have mid : isMid (f.val (G.terminal t)) = true := (Finset.mem_filter.mp hv).2
    rw [f.property] at mid
    cases t <;> contradiction
  obtain ⟨k,hk⟩ := CutParity.even_cut G c U eu free
  have term (e : Fin G.nE) :
      d e * c e = 2 * ((d e / 2) * c e) + CutParity.stub G c U e := by
    have eq := congrArg (· * c e) (site_parity (f.val (G.edge e).1) (f.val (G.edge e).2))
    change (d e) * _ = (2 * (d e / 2) + _) * _ at eq
    rw [Nat.add_mul, Nat.mul_assoc] at eq
    cases hl : isMid (f.val (G.edge e).1) <;> cases hr : isMid (f.val (G.edge e).2) <;>
      simpa [CutParity.stub, U, hl, hr] using eq
  have total : (∑ e, d e * c e) = 2 * ((∑ e, d e / 2 * c e) + k) := by
    simp_rw [term]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ + CutParity.cut G c U = _
    rw [hk]
    omega
  refine ⟨(∑ e, d e / 2 * c e) + k, ?_⟩
  have cast : (∑ e, (d e : ℝ) * (c e : ℝ)) =
      2 * (((∑ e, d e / 2 * c e) + k : ℕ) : ℝ) := by exact_mod_cast total
  have twice : 2 * pinnedCost c f = ∑ e, (d e : ℝ) * (c e : ℝ) := by
    simp only [pinnedCost, dualCost, lengthOf, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [d]
    ring
  linarith

/-- The two gates lie at the endpoints of the physical sleeve. Tag 0 and 2
are red, and tag 1 and 3 are blue. -/
def tagPair (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) :
    Fin 4 → Fin G.nV × Fin G.nV :=
  ![((G.edge e).1,G.terminal (.inl (red false))),((G.edge e).1,G.terminal (.inr (blue false))),
    ((G.edge e).2,G.terminal (.inl (red true))),((G.edge e).2,G.terminal (.inr (blue true)))]

def tagNetwork (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) : Network n m where
  nV := G.nV
  nE := G.nE + 4
  edge := Fin.addCases G.edge (tagPair e red blue)
  terminal := G.terminal
  terminal_injective := G.terminal_injective

noncomputable def tagCapacity (c : Fin G.nE → ℕ) (e : Fin G.nE) (x : ℝ) :
    Fin (G.nE + 4) → ℝ := Fin.addCases (fun j => if j = e then 0 else (c j : ℝ))
      ![x,1-x,x,1-x]

theorem tag_nonneg (c : Fin G.nE → ℕ) (e : Fin G.nE) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    ∀ j, 0 ≤ tagCapacity c e x j := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [tagCapacity, Fin.addCases_left]
    split <;> positivity
  · simp only [tagCapacity, Fin.addCases_right]
    fin_cases i <;> simp [lo,hi]

def cornerCapacity (c : Fin G.nE → ℕ) (e : Fin G.nE) (r : Bool) :
    Fin (G.nE + 4) → ℕ := Fin.addCases (fun j => if j = e then 0 else c j)
      (if r then ![1,0,1,0] else ![0,1,0,1])

theorem corner_cast (c : Fin G.nE → ℕ) (e : Fin G.nE) (r : Bool) (j : Fin (G.nE + 4)) :
    (cornerCapacity c e r j : ℝ) = tagCapacity c e (if r then 1 else 0) j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · by_cases h : i = e <;> simp [cornerCapacity, tagCapacity, h, Fin.addCases_left]
  · simp only [cornerCapacity, tagCapacity, Fin.addCases_right]
    cases r <;> fin_cases i <;> norm_num

private theorem erase_sum {k : ℕ} (e : Fin k) (f : Fin k → ℕ) :
    (∑ i, if i = e then 0 else f i) + f e = ∑ i, f i := by
  calc
    _ = (∑ i, if i = e then 0 else f i) + ∑ i, if i = e then f i else 0 := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = e <;> simp [h]

/-- Replacing the unit sleeve with one full tag at each gate preserves each
ordinary physical degree, irrespective of the chosen root at either gate. -/
theorem corner_degree (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool)
    (v : Fin G.nV) (away : ∀ s, v ≠ G.terminal s) :
    degree (tagNetwork e red blue) (cornerCapacity c e r) v = degree G c v := by
  let f (j : Fin G.nE) := (if (G.edge j).1 = v then c j else 0) +
    (if (G.edge j).2 = v then c j else 0)
  have off (t : Terminal n m) : G.terminal t ≠ v := (away t).symm
  unfold degree
  simp only [tagNetwork]
  rw [Fin.sum_univ_add]
  simp only [tagNetwork, cornerCapacity, Fin.addCases_left, Fin.addCases_right]
  have old (i : Fin G.nE) :
      (if (G.edge i).1 = v then (if i = e then 0 else c i) else 0) +
      (if (G.edge i).2 = v then (if i = e then 0 else c i) else 0)
      = if i = e then 0 else f i := by
    by_cases h : i = e <;> simp [h,f]
  simp_rw [old]
  rw [← erase_sum e f]
  apply congrArg (_ + ·)
  cases r <;> simp [Fin.sum_univ_four,tagPair,f,unit,off]

/-- Every positive-capacity edge is a unit copy, and the capacity-degree of
each nonterminal is four. Zero-capacity edge records are permitted. -/
def UnitFour (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  (∀ e, c e ≤ 1) ∧ ∀ v, (∀ s, v ≠ G.terminal s) → degree G c v = 4

theorem unitFour_corner (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) (normal : UnitFour G c) :
    UnitFour (tagNetwork e red blue) (cornerCapacity c e r) := by
  constructor
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [cornerCapacity,Fin.addCases_left]
      split
      · decide
      · exact normal.1 i
    · simp only [cornerCapacity,Fin.addCases_right]
      cases r <;> fin_cases i <;> decide
  · intro v away
    rw [corner_degree c e unit red blue r v away]
    exact normal.2 v away

noncomputable def ordinaryMass (G : Network n m) (c : Fin G.nE → ℕ) : ℕ := by
  classical
  exact ∑ e, if IsOrdinaryEdge G e then c e else 0

/-- The induction measure decreases by exactly the capacity of the removed
sleeve. All four added tags meet a true terminal. -/
theorem corner_ordinary_mass (c : Fin G.nE → ℕ) (e : Fin G.nE) (ord : IsOrdinaryEdge G e)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) :
    ordinaryMass (tagNetwork e red blue) (cornerCapacity c e r) + c e = ordinaryMass G c := by
  classical
  let f (j : Fin G.nE) := if IsOrdinaryEdge G j then c j else 0
  have taggedOld (j : Fin G.nE) : IsOrdinaryEdge (tagNetwork e red blue) (j.castAdd 4) ↔
      IsOrdinaryEdge G j := by simp [IsOrdinaryEdge,tagNetwork,Fin.addCases_left]
  have taggedNew (i : Fin 4) : ¬ IsOrdinaryEdge (tagNetwork e red blue) (i.natAdd G.nE) := by
    simp only [IsOrdinaryEdge,tagNetwork,Fin.addCases_right]
    intro h
    fin_cases i
    · exact h.2 (.inl (red false)) rfl
    · exact h.2 (.inr (blue false)) rfl
    · exact h.2 (.inl (red true)) rfl
    · exact h.2 (.inr (blue true)) rfl
  unfold ordinaryMass
  change (∑ j : Fin (G.nE + 4), if IsOrdinaryEdge (tagNetwork e red blue) j then _ else 0) + _ = _
  rw [Fin.sum_univ_add]
  simp only [taggedOld, taggedNew, if_false, Finset.sum_const_zero, add_zero,
    cornerCapacity, Fin.addCases_left]
  have old (i : Fin G.nE) : (if IsOrdinaryEdge G i then (if i = e then 0 else c i) else 0) =
      if i = e then 0 else f i := by by_cases h : i = e <;> simp [h,f]
  simp_rw [old]
  simpa only [f,if_pos ord] using erase_sum e f

noncomputable def gateFee (u : Site n m) (s : Terminal n m) : ℝ :=
  (siteDist u (natural s) : ℝ) / 2

private theorem opposite_fees (p : Site n m) (a : Fin n) (b : Fin m) :
    gateFee p (.inl a) ≤ gateFee p (.inr b) + 1 ∧
    gateFee p (.inr b) ≤ gateFee p (.inl a) + 1 := by
  have h := siteDist_triangle p (natural (.inr b)) (natural (.inl a))
  have k := siteDist_triangle p (natural (.inl a)) (natural (.inr b))
  change _ ≤ _ + 2 at h k
  have hh : (siteDist p (natural (.inl a)) : ℝ) ≤ (siteDist p (natural (.inr b)) : ℝ) + 2 := by
    exact_mod_cast h
  have kk : (siteDist p (natural (.inr b)) : ℝ) ≤ (siteDist p (natural (.inl a)) : ℝ) + 2 := by
    exact_mod_cast k
  unfold gateFee
  constructor <;> linarith

noncomputable def taggedPrice (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned (tagNetwork e red blue)) (x : ℝ) : ℝ :=
  ∑ j, lengthOf (G := tagNetwork e red blue) f.val j * tagCapacity c e x j

theorem taggedPrice_corner (c : Fin G.nE → ℕ) (e : Fin G.nE) (red : Bool → Fin n)
    (blue : Bool → Fin m) (f : Pinned (tagNetwork e red blue)) (r : Bool) :
    taggedPrice c e red blue f (if r then 1 else 0) = pinnedCost (cornerCapacity c e r) f := by
  simp only [taggedPrice,pinnedCost,dualCost,corner_cast]

private theorem price_expand (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned (tagNetwork e red blue)) (x : ℝ) :
    let u := f.val (G.edge e).1
    let v := f.val (G.edge e).2
    taggedPrice c e red blue f x =
      (∑ j, lengthOf (G := G) f.val j * (if j = e then 0 else (c j : ℝ))) +
      x * (gateFee u (.inl (red false)) + gateFee v (.inl (red true))) +
      (1-x) * (gateFee u (.inr (blue false)) + gateFee v (.inr (blue true))) := by
  have pin (s) : f.val (G.terminal s) = natural s := f.property s
  dsimp only
  unfold taggedPrice
  simp only [lengthOf, tagNetwork]
  rw [Fin.sum_univ_add]
  simp only [tagCapacity,lengthOf,tagNetwork,Fin.addCases_left,Fin.addCases_right]
  simp [Fin.sum_univ_four, tagPair, gateFee, pin]
  ring

def tagPin (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G) :
    Pinned (tagNetwork e red blue) := ⟨f.val,f.property⟩

private theorem retained_price (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1) (f : Pinned G) :
    let l := lengthOf (G := G) f.val
    (∑ j, l j * (if j = e then 0 else (c j : ℝ))) + l e = pinnedCost c f := by
  let l := lengthOf (G := G) f.val
  unfold pinnedCost dualCost
  calc
    _ = (∑ j, l j * (if j = e then 0 else (c j : ℝ))) +
        ∑ j, if j = e then l j else 0 := by simp [l]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : j = e <;> simp [he,unit,l]

theorem tag_price_offset (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G) (x : ℝ)
    (redFee : gateFee (f.val (G.edge e).1) (.inl (red false)) +
      gateFee (f.val (G.edge e).2) (.inl (red true)) = lengthOf (G := G) f.val e + 2)
    (blueFee : gateFee (f.val (G.edge e).1) (.inr (blue false)) +
      gateFee (f.val (G.edge e).2) (.inr (blue true)) = lengthOf (G := G) f.val e + 2) :
    taggedPrice c e red blue (tagPin e red blue f) x = pinnedCost c f + 2 := by
  let l := lengthOf (G := G) f.val
  have old : (∑ j, l j * (if j = e then 0 else (c j : ℝ))) + l e = pinnedCost c f :=
    retained_price c e unit f
  rw [price_expand]
  simp only [tagPin,redFee,blueFee]
  change (∑ j, l j * _) + x * (l e + 2) + (1-x) * (l e + 2) = _
  linarith only [old]

/-- On a center-to-midpoint sleeve, the tag on the midpoint side names
a nonowner of its color. Upstairs the fixed dual price increases by two
physical units, independently of the red share. -/
theorem center_midpoint_offset (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G) (a : Fin n) (b : Fin m)
    (center : f.val (G.edge e).1 = .center) (mid : f.val (G.edge e).2 = .midpoint a b)
    (ra : red true ≠ a) (bb : blue true ≠ b) (x : ℝ) :
    taggedPrice c e red blue (tagPin e red blue f) x = pinnedCost c f + 2 := by
  apply tag_price_offset c e unit
  · norm_num [gateFee,lengthOf,center,mid,natural,siteDist,leftPrice,ra]
  · norm_num [gateFee,lengthOf,center,mid,natural,siteDist,rightPrice,bb]

/-- Between two distinct midpoints each tag names a nonowner at its
own gate. The same two-unit offset holds on every share. -/
theorem midpoint_midpoint_offset (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G)
    (a d : Fin n) (b k : Fin m)
    (left : f.val (G.edge e).1 = .midpoint a b) (right : f.val (G.edge e).2 = .midpoint d k)
    (different : ¬ (a = d ∧ b = k)) (al : red false ≠ a) (ar : red true ≠ d)
    (bl : blue false ≠ b) (br : blue true ≠ k) (x : ℝ) :
    taggedPrice c e red blue (tagPin e red blue f) x = pinnedCost c f + 2 := by
  apply tag_price_offset c e unit
  · norm_num [gateFee,lengthOf,left,right,natural,siteDist,leftPrice,different,al,ar]
  · norm_num [gateFee,lengthOf,left,right,natural,siteDist,rightPrice,different,bl,br]

private theorem price_bounds (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned (tagNetwork e red blue)) {x : ℝ}
    (lo : 0 ≤ x) (hi : x ≤ 1) :
    taggedPrice c e red blue f x ≤ taggedPrice c e red blue f 0 + 2*x ∧
    taggedPrice c e red blue f x ≤ taggedPrice c e red blue f 1 + 2*(1-x) := by
  have a := opposite_fees (f.val (G.edge e).1) (red false) (blue false)
  have b := opposite_fees (f.val (G.edge e).2) (red true) (blue true)
  simp only [price_expand]
  constructor
  · nlinarith only [mul_nonneg lo (sub_nonneg.mpr (add_le_add a.1 b.1))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (add_le_add a.2 b.2))]

private theorem integer_endpoint {t k : ℕ} {y δ : ℝ} (reaches : (t : ℝ) ≤ y)
    (bound : y ≤ k + δ) (small : δ < 1) : (t : ℝ) ≤ k := by
  by_contra! h
  have nk : k < t := by exact_mod_cast h
  have gap : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt nk
  linarith

/-- On the graph with the selected unit edge deleted and four gate-to-root
tags added, reaching an integer target with a strict color majority allows
one to send the entire unit to the majority color while still reaching
the target. There are no restrictions on the sizes of the two parts. -/
theorem majority_tag_capacity (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (eu : InnerEuler G c) (red : Bool → Fin n) (blue : Bool → Fin m)
    (dual : PinnedDuality (tagNetwork e red blue)) (target : ℕ) {x : ℝ}
    (lo : 0 ≤ x) (hi : x ≤ 1)
    (feas : Reaches (tagNetwork e red blue) (tagCapacity c e x) target) :
    (x < 1/2 → Reaches (tagNetwork e red blue) (tagCapacity c e 0) target) ∧
    (1/2 < x → Reaches (tagNetwork e red blue) (tagCapacity c e 1) target) := by
  let H := tagNetwork e red blue
  have row (f : Pinned H) : (target : ℝ) ≤ taggedPrice c e red blue f x :=
    (real_target_iff_rows dual _ (tag_nonneg c e lo hi) _).1 feas f
  have integral (f : Pinned H) (r : Bool) :
      ∃ k : ℕ, taggedPrice c e red blue f (if r then 1 else 0) = (k : ℝ) := by
    have hc : InnerEuler H (cornerCapacity c e r) := by
      intro v away
      rw [corner_degree c e unit red blue r v away]
      exact eu v away
    obtain ⟨k,h⟩ := pinnedCost_integer_of_euler _ hc f
    refine ⟨k,?_⟩
    simpa only [taggedPrice,pinnedCost,dualCost,corner_cast] using h
  constructor
  · intro hx
    apply (real_target_iff_rows dual _ (tag_nonneg c e (by norm_num) (by norm_num)) _).2
    intro f
    obtain ⟨k,hk⟩ := integral f false
    change taggedPrice c e red blue f 0 = (k : ℝ) at hk
    change (target : ℝ) ≤ taggedPrice c e red blue f 0
    rw [hk]
    have h := (price_bounds c e red blue f lo hi).1
    rw [hk] at h
    exact integer_endpoint (row f) h (by linarith)
  · intro hx
    apply (real_target_iff_rows dual _ (tag_nonneg c e (by norm_num) (by norm_num)) _).2
    intro f
    obtain ⟨k,hk⟩ := integral f true
    change taggedPrice c e red blue f 1 = (k : ℝ) at hk
    change (target : ℝ) ≤ taggedPrice c e red blue f 1
    rw [hk]
    have h := (price_bounds c e red blue f lo hi).2
    rw [hk] at h
    exact integer_endpoint (row f) h (by linarith)

/-- Under induction on total ordinary capacity, an off-half tag share
produces a strictly smaller integer Eulerian instance and an optimum there
on the very same grid, reaching the prescribed integer target. -/
theorem grid_surgery_at_majority_corners (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c) (red : Bool → Fin n) (blue : Bool → Fin m)
    (dual : PinnedDuality (tagNetwork e red blue)) (target k : ℕ)
    (inductionHyp : ∀ b : Bool, InnerEuler (tagNetwork e red blue) (cornerCapacity c e b) →
      ordinaryMass (tagNetwork e red blue) (cornerCapacity c e b) < ordinaryMass G c →
      GridOpt (tagNetwork e red blue) (cornerCapacity c e b) k)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) (off : x ≠ 1/2)
    (feas : Reaches (tagNetwork e red blue) (tagCapacity c e x) target) :
    ∃ b : Bool, (if b then 1/2 < x else x < 1/2) ∧ let H := tagNetwork e red blue
      let d := cornerCapacity c e b
      ordinaryMass H d < ordinaryMass G c ∧ ∃ F : Stock H,
        Optimal H d F ∧ OnGrid k F ∧ (target : ℝ) ≤ value F := by
  have rounded := majority_tag_capacity c e unit eu red blue dual target lo hi feas
  have corner : ∃ b : Bool, (if b then 1/2 < x else x < 1/2) ∧ Reaches (tagNetwork e red blue)
      (tagCapacity c e (if b then 1 else 0)) target := by
    rcases lt_or_gt_of_ne off with h | h
    · exact ⟨false,h,rounded.1 h⟩
    · exact ⟨true,h,rounded.2 h⟩
  obtain ⟨b,majority,F,nn,cap,reward⟩ := corner
  have decr := corner_ordinary_mass c e ord red blue b
  rw [unit] at decr
  have smaller : ordinaryMass (tagNetwork e red blue) (cornerCapacity c e b) < ordinaryMass G c :=
    by omega
  have parentEuler : InnerEuler (tagNetwork e red blue) (cornerCapacity c e b) := by
    intro v away
    rw [corner_degree c e unit red blue b v away]
    exact eu v away
  obtain ⟨S,opt,grid⟩ := inductionHyp b parentEuler smaller
  refine ⟨b,majority,smaller,S,opt,grid,reward.trans (opt.2 F ⟨nn,?_⟩)⟩
  intro j
  simpa only [corner_cast] using cap j

theorem grid_surgery_at_majority (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c) (red : Bool → Fin n) (blue : Bool → Fin m)
    (dual : PinnedDuality (tagNetwork e red blue)) (target k : ℕ)
    (inductionHyp : ∀ (H : Network n m) (d : Fin H.nE → ℕ),
      InnerEuler H d → ordinaryMass H d < ordinaryMass G c → GridOpt H d k)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) (off : x ≠ 1/2)
    (feas : Reaches (tagNetwork e red blue) (tagCapacity c e x) target) :
    ∃ b : Bool, (if b then 1/2 < x else x < 1/2) ∧ let H := tagNetwork e red blue
      let d := cornerCapacity c e b
      ordinaryMass H d < ordinaryMass G c ∧ ∃ F : Stock H,
        Optimal H d F ∧ OnGrid k F ∧ (target : ℝ) ≤ value F :=
  grid_surgery_at_majority_corners c e unit ord eu red blue dual target k
    (fun _ => inductionHyp _ _) lo hi off feas

theorem grid_surgery_of_majority (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c) (red : Bool → Fin n) (blue : Bool → Fin m)
    (dual : PinnedDuality (tagNetwork e red blue)) (target k : ℕ)
    (inductionHyp : ∀ (H : Network n m) (d : Fin H.nE → ℕ),
      InnerEuler H d → ordinaryMass H d < ordinaryMass G c → GridOpt H d k)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) (off : x ≠ 1/2)
    (feas : Reaches (tagNetwork e red blue) (tagCapacity c e x) target) :
    ∃ b : Bool, let H := tagNetwork e red blue
      let d := cornerCapacity c e b
      ordinaryMass H d < ordinaryMass G c ∧ ∃ F : Stock H,
        Optimal H d F ∧ OnGrid k F ∧ (target : ℝ) ≤ value F := by
  obtain ⟨b,_,cert⟩ := grid_surgery_at_majority c e unit ord eu red blue dual target k
    inductionHyp lo hi off feas
  exact ⟨b,cert⟩

def leftActive (r : Bool) : Fin 4 := if r then 0 else 1
def rightActive (r : Bool) : Fin 4 := if r then 2 else 3

theorem active_tag_price (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (f : Pinned G) (r : Bool) :
    let l := lengthOf (G := tagNetwork e red blue) (tagPin e red blue f).val
    l ((leftActive r).natAdd G.nE) + l ((rightActive r).natAdd G.nE) =
    if r then gateFee (f.val (G.edge e).1) (.inl (red false)) +
      gateFee (f.val (G.edge e).2) (.inl (red true))
    else gateFee (f.val (G.edge e).1) (.inr (blue false)) +
      gateFee (f.val (G.edge e).2) (.inr (blue true)) := by
  dsimp only
  simp only [lengthOf,tagPin,tagNetwork,Fin.addCases_right]
  cases r <;> simp [leftActive,rightActive,tagPair,gateFee,f.property]

/-- The two active tag prices recover the removed sleeve price plus the
fixed offset. A positive sleeve therefore makes a two-tag route too long. -/
theorem active_tags_expensive (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) (f : Pinned G)
    (hp : 0 < lengthOf (G := G) f.val e)
    (offset : taggedPrice c e red blue (tagPin e red blue f) (if r then 1 else 0) = pinnedCost c f + 2) :
    let l := lengthOf (G := tagNetwork e red blue) (tagPin e red blue f).val
    2 < l ((leftActive r).natAdd G.nE) + l ((rightActive r).natAdd G.nE) := by
  dsimp only
  rw [active_tag_price]
  rw [price_expand] at offset
  have old := retained_price c e unit f
  dsimp only at old
  cases r <;> simp only [tagPin,Bool.false_eq_true,if_false,if_true,sub_zero,sub_self,
    zero_mul,one_mul,add_zero] at offset ⊢ <;> linarith

theorem positive_used_capacity {c : Fin G.nE → ℕ} {F : Stock G} (feas : Feasible G c F)
    {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w) {e : Fin G.nE}
    (used : p.uses e) : 0 < c e := by
  let mass (z : Route G × ℝ) := if z.1.uses e then z.2 else 0
  have nn (a : ℝ) (ha : a ∈ F.map mass) : 0 ≤ a := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    unfold mass
    split
    · exact feas.1 z hz
    · exact le_rfl
  have bound := List.single_le_sum nn (mass (p,w)) (List.mem_map_of_mem mem)
  change (if p.uses e then w else 0) ≤ load F e at bound
  rw [if_pos used] at bound
  exact_mod_cast pos.trans_le (bound.trans (feas.2 e))

private theorem two_fees_le {l : Fin G.nE → ℝ} (nn : ∀ e, 0 ≤ l e) (p : Route G)
    {i j : Fin G.nE} (ne : i ≠ j) (hi : p.uses i) (hj : p.uses j) :
    l i + l j ≤ pathLength l p := by
  let a := fun k => if p.uses k then l k else 0
  have bound : ∑ k ∈ ({i,j} : Finset (Fin G.nE)), a k ≤ ∑ k, a k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro k _ _
      dsimp [a]
      split <;> first | exact nn _ | exact le_rfl)
  simpa [a,ne,hi,hj,pathLength] using bound

/-- For a tight stock at an integral corner, a positive route can touch at
most one of the four tags. Inactive tags have capacity zero. The price of
the two active tags exceeds the maximum terminal reward. -/
theorem corner_tag_unique (c : Fin G.nE → ℕ) (e : Fin G.nE) (red : Bool → Fin n)
    (blue : Bool → Fin m) (r : Bool) (f : Pinned (tagNetwork e red blue))
    {F : Stock (tagNetwork e red blue)} (feas : Feasible _ (cornerCapacity c e r) F)
    (attain : value F = pinnedCost (cornerCapacity c e r) f)
    (expensive : 2 < lengthOf (G := tagNetwork e red blue) f.val ((leftActive r).natAdd G.nE) +
      lengthOf (G := tagNetwork e red blue) f.val ((rightActive r).natAdd G.nE))
    {p : Route (tagNetwork e red blue)} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w)
    {i j : Fin 4} (hi : p.uses (i.natAdd G.nE)) (hj : p.uses (j.natAdd G.nE)) : i = j := by
  have active (t : Fin 4) (ht : p.uses (t.natAdd G.nE)) :
      t = leftActive r ∨ t = rightActive r := by
    have h := positive_used_capacity feas mem pos ht
    simp only [cornerCapacity,Fin.addCases_right] at h
    cases r <;> fin_cases t <;> simp_all [leftActive,rightActive]
  have noBoth (hl : p.uses ((leftActive r).natAdd G.nE))
      (hr : p.uses ((rightActive r).natAdd G.nE)) : False := by
    have distinct : (leftActive r).natAdd G.nE ≠ (rightActive r).natAdd G.nE := by
      intro h
      have values := congrArg Fin.val h
      change G.nE + (leftActive r).val = G.nE + (rightActive r).val at values
      have eq : leftActive r = rightActive r := Fin.ext (Nat.add_left_cancel values)
      cases r
      · exact (by decide : leftActive false ≠ rightActive false) eq
      · exact (by decide : leftActive true ≠ rightActive true) eq
    have adm := pinned_admissible (G := tagNetwork e red blue) f.val f.property
    have both := two_fees_le adm.1 p distinct hl hr
    have tight := tight_of_positive_weight adm feas attain (p,w) mem pos
    change pathLength _ p = (dist p.src p.dst : ℝ) at tight
    rw [tight] at both
    have max (s t : Terminal n m) : dist s t ≤ 2 := by
      cases s <;> cases t <;> simp [dist] <;> split <;> decide
    have max' : (dist p.src p.dst : ℝ) ≤ 2 := by exact_mod_cast max p.src p.dst
    linarith
  rcases active i hi with rfl | rfl <;> rcases active j hj with rfl | rfl
  · rfl
  · exact False.elim (noBoth hi hj)
  · exact False.elim (noBoth hj hi)
  · rfl

end Multiflow.DoubleClique.Island
