import Multiflow.Existence.Bridges.DoubleCliqueBranchParityThreeArms

/-! Two opposite-color singleton sites can both use their respective
donors whenever each can reach its donor along two disjoint ordinary
paths. The paths of different colors may overlap. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity TerminalArmEdge
open private arm_not_ord from Multiflow.Existence.Bridges.DoubleCliqueBranchParitySameRoot
variable {n m : ℕ} {G : Network n m}

private theorem color_of_far {r t : Terminal n m} (far : dist r t = 2) : r.isLeft = t.isLeft := by
  cases r <;> cases t <;> simp_all [dist]

private theorem opposite_colors {r t : Terminal n m} (opp : dist r t = 1) : r.isLeft ≠ t.isLeft := by
  cases r <;> cases t <;> simp [dist] at * <;> split_ifs at opp <;> contradiction

theorem ArmDonation.color {a : Index G} (D : ArmDonation a) {x : Index G} (hx : x ∈ D.arms) :
    (root a).isLeft = (root x).isLeft := by
  simp only [arms,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rfl
  · exact color_of_far D.farLeft
  · exact color_of_far D.farRight

theorem UniqueCenterFailure.donation (B : UniqueCenterFailure n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (a b : Index B.G) (only : branching B.G = {base a,base b}) (weak : dist (root a) (root b) ≠ 2) :
    Nonempty (ArmDonation a) := by
  obtain ⟨x,y,ne,loc,farx,fary⟩ := B.two_branch_weak_donor dual a b only weak
  exact ⟨⟨x,y,ne,loc,farx,fary,B.distinct_same_color_arms dual (ordinary x) _ _ (fun eq => ne (Subtype.ext eq))
    _ _ (joins x) (loc ▸ joins y)⟩⟩

private theorem donation_closed (B : UniqueCenterFailure n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    {a : Index B.G} (D : ArmDonation a) (atA : base a ∈ branching B.G) :
    ∀ x ∈ D.arms, ∀ y : Index B.G, base y = base x → y ∈ D.arms := by
  have singleton := B.branch_fiber dual a atA
  have pair : armFiber B.G (base D.left) = {D.left,D.right} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact mem_armFiber.mpr rfl
      · obtain rfl := Finset.mem_singleton.mp hj
        exact mem_armFiber.mpr D.together.symm
    · have size := B.fiber_size dual (root a) (ordinary D.left)
      have bounds := B.ordinary_degree_bounds dual red blue (root a) _ (ordinary D.left)
      simp [D.different]
      omega
  intro x hx y loc
  have mem := mem_armFiber.mpr loc
  simp only [ArmDonation.arms,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · rw [singleton,Finset.mem_singleton] at mem
    exact .inl mem
  · rw [pair,Finset.mem_insert,Finset.mem_singleton] at mem
    exact .inr mem
  · rw [← D.together,pair,Finset.mem_insert,Finset.mem_singleton] at mem
    exact .inr mem

def ArmDonation.Linked {a : Index G} (D : ArmDonation a) : Prop :=
  ∃ xs ys, G.WalksTo (base a) xs (base D.left) ∧ G.WalksTo (base a) ys (base D.left) ∧
    (∀ e ∈ xs.map Prod.fst, IsOrdinaryEdge G e) ∧ (∀ e ∈ ys.map Prod.fst, IsOrdinaryEdge G e) ∧
    (∀ e ∈ xs.map Prod.fst, e ∉ ys.map Prod.fst)

/-- Under the two disjoint path conditions, the original graph itself
has a terminal-saturating half-integral optimal stock. -/
theorem UniqueCenterFailure.two_donations_grid (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (a b : Index B.G) (only : branching B.G = {base a,base b}) (opp : dist (root a) (root b) = 1)
    (D : ArmDonation a) (E : ArmDonation b) (pathsD : D.Linked) (pathsE : E.Linked) :
    GridOpt B.G B.c 2 := by
  classical
  let K := D.arms ∪ E.arms
  let A := {x : Index B.G // x ∉ K}
  let edge : A ↪ Fin B.G.nE := ⟨fun z => z.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let site (z : A) := base z.val
  let label (z : A) := root z.val
  have di : Disjoint D.arms E.arms := Finset.disjoint_left.mpr
    (fun _ hd he => opposite_colors opp ((D.color hd).trans (E.color he).symm))
  have closed (x : Index B.G) (hx : x ∈ K) (y : Index B.G) (yloc : base y = base x) : y ∈ K := by
    rcases Finset.mem_union.mp hx with hd|he
    · exact Finset.mem_union_left _ (donation_closed B dual red blue D (by rw [only]; simp) x hd y yloc)
    · exact Finset.mem_union_right _ (donation_closed B dual red blue E (by rw [only]; simp) x he y yloc)
  have aK : a ∈ K := Finset.mem_union_left _ (by simp [ArmDonation.arms])
  have bK : b ∈ K := Finset.mem_union_right _ (by simp [ArmDonation.arms])
  have noSingle (w : Fin B.G.nV) : ¬ ∃! z : A, site z = w := by
    rintro ⟨z,hw,uniq⟩
    have singleton : armFiber B.G w = {z.val} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_armFiber.mpr hw,?_⟩
      intro j hj
      have jw := mem_armFiber.mp hj
      let y : A := ⟨j,fun hk => z.property (closed j hk z.val (hw.trans jw.symm))⟩
      exact congrArg Subtype.val (uniq y jw)
    have count := B.fiber_size dual (root a) (show Ordinary B.G w from hw ▸ ordinary z.val)
    rw [singleton,Finset.card_singleton] at count
    have bran : w ∈ branching B.G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    rw [only,Finset.mem_insert,Finset.mem_singleton] at bran
    exact z.property (bran.elim (fun h => closed a aK z.val (hw.trans h)) (fun h => closed b bK z.val (hw.trans h)))
  obtain ⟨σ,same,moves⟩ := ArmCycles.rotate_fibers site noSingle
  have gain (z : A) : dist (label z) (label (σ z)) = 2 := B.distinct_same_color_arms dual
    (ordinary z.val) _ _ (edge.injective.ne (moves z).symm) _ _ (joins z.val)
    (by change B.G.Joins (edge (σ z)) (site z) _; rw [← same z]; exact joins (σ z).val)
  obtain ⟨xl,yl,xw,yw,ox,oy,sep⟩ := pathsD
  obtain ⟨F,posF,halfF,valF,feeF⟩ := D.stock xl yl xw yw ox oy sep
  obtain ⟨xr,yr,xw,yw,ox,oy,sep⟩ := pathsE
  obtain ⟨J,posJ,halfJ,valJ,feeJ⟩ := E.stock xr yr xw yw ox oy sep
  have budget (e : Fin B.G.nE) : load F e + load J e ≤ 1 := by
    obtain ⟨_,left⟩ := feeF e
    obtain ⟨_,right⟩ := feeJ e
    by_cases od : IsOrdinaryEdge B.G e
    · have clear (Z : Finset (Index B.G)) : ¬ ∃ x ∈ Z, x.val = e := by
        rintro ⟨x,_,rfl⟩
        exact arm_not_ord x od
      simp only [clear,if_false,od,if_true] at left right
      linarith
    · simp only [od,if_false] at left right
      by_cases h : ∃ j ∈ D.arms, j.val = e
      · obtain ⟨j,hj,rfl⟩ := h
        have no : ¬ ∃ z ∈ E.arms, z.val = j.val := by
          rintro ⟨z,hz,eq⟩
          exact Finset.disjoint_left.mp di hj (Subtype.ext eq ▸ hz)
        rw [if_neg no] at right
        rw [if_pos ⟨j,hj,rfl⟩] at left
        linarith
      · rw [if_neg h] at left
        split_ifs at right <;> linarith
  have count : Fintype.card (Index B.G) = Fintype.card A + 6 := by
    have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    have complement : Finset.univ.filter (fun z : Index B.G => z ∉ K) = Finset.univ \ K := by ext; simp
    have cardK : K.card = 6 := by rw [Finset.card_union_of_disjoint di,D.card_arms,E.card_arms]
    simpa only [A,Fintype.card_subtype,complement,cardK,Finset.card_univ] using total.symm
  apply ArmCycles.routes_with_transit edge site label (fun z => ordinary z.val) (fun z => joins z.val)
    σ same gain moves B.one (F ++ J)
  · refine ⟨fun z hz => (List.mem_append.mp hz).elim (posF z) (posJ z),fun e => ?_⟩
    have add : load (F ++ J) e = load F e + load J e := by simp [load]
    simpa [add,B.one] using budget e
  · exact fun z hz => (List.mem_append.mp hz).elim (halfF z) (halfJ z)
  · intro z
    have d : ¬ ∃ x ∈ D.arms, x.val = edge z := by
      rintro ⟨x,hx,eq⟩
      exact z.property (Subtype.ext eq ▸ Finset.mem_union_left _ hx)
    have e : ¬ ∃ x ∈ E.arms, x.val = edge z := by
      rintro ⟨x,hx,eq⟩
      exact z.property (Subtype.ext eq ▸ Finset.mem_union_right _ hx)
    have hf := feeF (edge z)
    have hj := feeJ (edge z)
    have no : ¬ IsOrdinaryEdge B.G (edge z) := arm_not_ord z.val
    simp only [d,e,if_false,no] at hf hj
    have add : load (F ++ J) (edge z) = load F (edge z) + load J (edge z) := by simp [load]
    rw [add]; linarith
  · have sub : value (F ++ J) = value F + value J := by simp [value]
    rw [B.terminal_count,sub,valF,valJ]
    exact_mod_cast count

end
end Multiflow.DoubleClique.Island
