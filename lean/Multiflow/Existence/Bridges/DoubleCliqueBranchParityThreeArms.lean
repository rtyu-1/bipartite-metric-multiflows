import Multiflow.Existence.Bridges.DoubleCliqueBranchParitySameRoot

/-! Send a half along each of two disjoint ordinary paths from a single
arm to two distinct donor arms. The two donor arms also turn locally by
one half. These three paths saturate all three terminal arms. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity TerminalArmEdge
open private arm_route arm_not_ord from Multiflow.Existence.Bridges.DoubleCliqueBranchParitySameRoot
variable {n m : ℕ} {G : Network n m}

structure ArmDonation (a : Index G) where
  left : Index G
  right : Index G
  different : left ≠ right
  together : base left = base right
  farLeft : dist (root a) (root left) = 2
  farRight : dist (root a) (root right) = 2
  farPair : dist (root left) (root right) = 2

namespace ArmDonation
variable {a : Index G} (D : ArmDonation a)

def arms : Finset (Index G) := {a,D.left,D.right}

theorem away_left : a ≠ D.left := by
  intro eq
  have h := D.farLeft
  rw [congrArg root eq] at h
  cases s : root D.left <;> simp [s,dist] at h

theorem away_right : a ≠ D.right := by
  intro eq
  have h := D.farRight
  rw [congrArg root eq] at h
  cases s : root D.right <;> simp [s,dist] at h

theorem card_arms : D.arms.card = 3 := by
  simp [arms,D.away_left,D.away_right,D.different]

/-- The physical edge budget of the three actual proper terminal routes.
Each ordinary edge carries at most a half, even if another group uses it. -/
theorem stock (xs ys : PhysicalSteps G)
    (xwalk : G.WalksTo (base a) xs (base D.left)) (ywalk : G.WalksTo (base a) ys (base D.left))
    (ordX : ∀ e ∈ xs.map Prod.fst, IsOrdinaryEdge G e) (ordY : ∀ e ∈ ys.map Prod.fst, IsOrdinaryEdge G e)
    (dis : ∀ e ∈ xs.map Prod.fst, e ∉ ys.map Prod.fst) :
    ∃ F : Stock G, (∀ z ∈ F, 0 ≤ z.2) ∧ OnGrid 2 F ∧ value F = 3 ∧
      ∀ e, 0 ≤ load F e ∧ load F e ≤
        if ∃ j ∈ D.arms, j.val = e then 1 else if IsOrdinaryEdge G e then 1/2 else 0 := by
  classical
  obtain ⟨p,farP,ps⟩ := arm_route a D.left D.farLeft xs xwalk ordX
  obtain ⟨q,farQ,qs⟩ := arm_route a D.right D.farRight ys (D.together ▸ ywalk) ordY
  obtain ⟨r,farR,rs⟩ := arm_route D.left D.right D.farPair [] D.together (by simp)
  have localTurn (e) (used : r.uses e = true) : e = D.left.val ∨ e = D.right.val := by simpa using rs e used
  let F : Stock G := [(p,1/2),(q,1/2),(r,1/2)]
  have weights (z : Route G × ℝ) (mem : z ∈ F) : z.2 = 1/2 := by
    simp only [F,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  refine ⟨F,fun z mem => by rw [weights z mem]; norm_num,fun z mem => ⟨1,by rw [weights z mem]; norm_num⟩,
    by norm_num [F,value,farP,farQ,farR],?_⟩
  intro e
  have bill : load F e = (if p.uses e then 1/2 else 0) + (if q.uses e then 1/2 else 0) +
      (if r.uses e then 1/2 else 0) := by simp [load,F]; ring
  rw [bill]
  constructor
  · split_ifs <;> norm_num
  have differs {x y : Index G} (ne : x ≠ y) : x.val ≠ y.val := fun h => ne (Subtype.ext h)
  have below : ¬ (p.uses e = true ∧ q.uses e = true ∧ r.uses e = true) := by
    rintro ⟨hp,hq,hr⟩
    rcases localTurn e hr with rfl|rfl
    · rcases qs _ hq with eq|eq|h
      · exact differs D.away_left.symm eq
      · exact differs D.different eq
      · exact arm_not_ord D.left (ordY _ h)
    · rcases ps _ hp with eq|eq|h
      · exact differs D.away_right.symm eq
      · exact differs D.different.symm eq
      · exact arm_not_ord D.right (ordX _ h)
  by_cases own : ∃ j ∈ D.arms, j.val = e
  · rw [if_pos own]
    split_ifs <;> simp_all
    all_goals norm_num
  rw [if_neg own]
  have other (j : Index G) (hj : j ∈ D.arms) : e ≠ j.val := fun eq => own ⟨j,hj,eq.symm⟩
  have notA := other a (by simp [arms])
  have notL := other D.left (by simp [arms])
  have notR := other D.right (by simp [arms])
  have noTurn : r.uses e = false := Bool.eq_false_iff.mpr (fun hr => (localTurn e hr).elim notL notR)
  have inX (hp : p.uses e = true) : e ∈ xs.map Prod.fst := ((ps e hp).resolve_left notA).resolve_left notL
  have inY (hq : q.uses e = true) : e ∈ ys.map Prod.fst := ((qs e hq).resolve_left notA).resolve_left notR
  simp only [noTurn,Bool.false_eq_true,if_false,add_zero]
  by_cases hp : p.uses e = true
  · have he := inX hp
    have hq : q.uses e = false := Bool.eq_false_iff.mpr (fun h => dis e he (inY h))
    simp [hp,hq,ordX e he]
  · by_cases hq : q.uses e = true
    · simp [hp,hq,ordY e (inY hq)]
    · simp [hp,hq]; split <;> norm_num

end ArmDonation
end
end Multiflow.DoubleClique.Island
