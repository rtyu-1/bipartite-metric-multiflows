import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyMatching
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryPaid

/-! Price every actual geodesic in a tight shaved stock using a signed
debit on each port, retaining arbitrary terminal names on both sides. -/
namespace Multiflow.DoubleClique.Island.FourFork
noncomputable section
open scoped Classical
open private incident neighbor_unique reorder from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
open private weightedLength interchange from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
  (D : FourFork G c v)

def permuted (σ : Equiv.Perm FourPorts) := reorder D σ

private theorem portOf {e u} (one : ∀ e, c e = 1) (h : G.Joins e v u) :
    ∃ i, D.arm i = e ∧ D.neighbor i = u := by
  obtain ⟨i,rfl⟩ := D.cover e (by rw [one]; decide) (incident h)
  exact ⟨i,rfl,neighbor_unique (D.joined i) h⟩

private theorem split_visit (one : ∀ e, c e = 1) (xs : PhysicalSteps G)
    {s t : Fin G.nV} (walk : G.WalksTo s xs t) (hs : s ≠ v) (ht : t ≠ v)
    (used : v ∈ xs.map Prod.snd) : ∃ (A B : PhysicalSteps G) (i j : FourPorts),
      xs = A ++ (D.arm i,v)::(D.arm j,D.neighbor j)::B ∧
      G.WalksTo s A (D.neighbor i) ∧ G.WalksTo (D.neighbor j) B t := by
  induction xs generalizing s with
  | nil => simp at used
  | cons z xs ih =>
    obtain ⟨e,w⟩ := z
    rcases List.mem_cons.mp used with eq|tail
    · change v = w at eq
      subst w
      obtain ⟨i,hi,ni⟩ := D.portOf one walk.1.symm
      cases xs with
      | nil => exact (ht (show v = t from walk.2).symm).elim
      | cons z ys =>
        obtain ⟨f,u⟩ := z
        obtain ⟨j,hj,nj⟩ := D.portOf one walk.2.1
        exact ⟨[],ys,i,j,by simp [hi,hj,nj],ni.symm,nj.symm ▸ walk.2.2⟩
    · by_cases h : w = v
      · subst w
        obtain ⟨i,hi,ni⟩ := D.portOf one walk.1.symm
        cases xs with
        | nil => simp at tail
        | cons z ys =>
          obtain ⟨f,u⟩ := z
          obtain ⟨j,hj,nj⟩ := D.portOf one walk.2.1
          exact ⟨[],ys,i,j,by simp [hi,hj,nj],ni.symm,nj.symm ▸ walk.2.2⟩
      · obtain ⟨A,B,i,j,eq,left,right⟩ := ih walk.2 h tail
        exact ⟨(e,w)::A,B,i,j,by simp [eq],⟨walk.1,left⟩,right⟩

def debit (τ f : Pinned G) (i : FourPorts) : ℝ :=
  1 - (siteDist (τ.val (D.neighbor i)) (f.val (D.neighbor i)) : ℝ) / 2

def signedPrice (τ f : Pinned G) (e : Fin G.nE) : ℝ :=
  if h : ∃ i, D.arm i = e then D.debit τ f h.choose else lengthOf f.val e

@[simp] theorem signedPrice_arm (τ f : Pinned G) (i) :
    D.signedPrice τ f (D.arm i) = D.debit τ f i := by
  have h : ∃ j, D.arm j = D.arm i := ⟨i,rfl⟩
  simp [signedPrice,h,D.arm.injective h.choose_spec]

private theorem real_walk_bound (f : Pinned G) (xs : PhysicalSteps G) {u w}
    (walk : G.WalksTo u xs w) : (siteDist (f.val u) (f.val w) : ℝ) ≤
      2 * (xs.map fun z => lengthOf f.val z.1).sum := by
  rw [← twice_prices]
  exact_mod_cast distance_le_siteCost f.val xs walk

private theorem clean_prices (τ f : Pinned G) (xs : PhysicalSteps G)
    (priced : ∀ i, lengthOf τ.val (D.arm i) = 1)
    (zero : (xs.map fun z => lengthOf τ.val z.1).sum = 0) :
    (xs.map fun z => D.signedPrice τ f z.1) = xs.map fun z => lengthOf f.val z.1 := by
  apply List.map_congr_left
  intro z hz
  unfold signedPrice
  split
  · rename_i hit
    obtain ⟨i,hi⟩ := hit
    have member : lengthOf τ.val z.1 ∈ xs.map (fun a => lengthOf τ.val a.1) := List.mem_map_of_mem hz
    have nn := (pinned_admissible τ.val τ.property).1
    have bound := List.single_le_sum (fun a ha => by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      exact nn b.1) _ member
    rw [zero,← hi,priced] at bound
    norm_num at bound
  · rfl

theorem signed_route (one : ∀ e, c e = 1) (τ f : Pinned G)
    (priced : ∀ i, lengthOf τ.val (D.arm i) = 1)
    (r : Route G) (geo : pathLength (lengthOf τ.val) r = (dist r.src r.dst : ℝ)) :
    (dist r.src r.dst : ℝ) ≤ pathLength (D.signedPrice τ f) r := by
  rw [pathLength_eq_steps] at geo ⊢
  by_cases visit : v ∈ r.steps.map Prod.snd
  · obtain ⟨A,B,i,j,shape,left,right⟩ :=
      D.split_visit one _ r.walksTo (D.ordinary _).symm (D.ordinary _).symm visit
    have bound : dist r.src r.dst ≤ 2 := by
      rcases r.src with a|a <;> rcases r.dst with b|b <;> simp [dist] <;> split <;> decide
    have nn (s : PhysicalSteps G) : 0 ≤ (s.map fun z => lengthOf τ.val z.1).sum := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
      exact (pinned_admissible τ.val τ.property).1 _
    rw [shape] at geo ⊢
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,priced,signedPrice_arm] at geo ⊢
    have ub : (dist r.src r.dst : ℝ) ≤ 2 := by exact_mod_cast bound
    have za : (A.map fun z => lengthOf τ.val z.1).sum = 0 := by linarith [nn A,nn B]
    have zb : (B.map fun z => lengthOf τ.val z.1).sum = 0 := by linarith [nn A,nn B]
    have forced {s t} (xs : PhysicalSteps G) (hw : G.WalksTo s xs t)
        (z : (xs.map fun j => lengthOf τ.val j.1).sum = 0) : τ.val s = τ.val t := by
      apply (siteDist_eq_zero _ _).mp
      have bnd := real_walk_bound τ xs hw
      rw [z,mul_zero] at bnd
      exact_mod_cast Nat.le_zero.mp (show siteDist (τ.val s) (τ.val t) ≤ 0 by exact_mod_cast bnd)
    have ha := forced A left za
    have hb := forced B right zb
    rw [τ.property] at ha hb
    have l := real_walk_bound f A left
    have h := real_walk_bound f B right
    rw [f.property,ha] at l
    rw [f.property,← hb,siteDist_symm (f.val (D.neighbor j))] at h
    rw [D.clean_prices τ f A priced za,D.clean_prices τ f B priced zb]
    unfold debit
    linarith
  · have clean : (r.steps.map fun z => D.signedPrice τ f z.1) =
        r.steps.map fun z => lengthOf f.val z.1 := by
      apply List.map_congr_left
      intro z hz
      unfold signedPrice
      split
      · rename_i hit
        obtain ⟨i,hi⟩ := hit
        have seen := endpoints_visited r.steps r.walksTo
          (show D.arm i ∈ r.steps.map Prod.fst by rw [hi]; exact List.mem_map_of_mem hz)
        have no : v ∉ G.terminal r.src :: r.steps.map Prod.snd := by
          simp [D.ordinary,visit]
        rcases D.joined i with edge|edge
        · exact (no (by simpa [edge] using seen.1)).elim
        · exact (no (by simpa [edge] using seen.2)).elim
      · rfl
    rw [clean,← pathLength_eq_steps]
    exact (pinned_admissible f.val f.property).2 r

theorem signed_stock (one : ∀ e, c e = 1) (τ f : Pinned G)
    (priced : ∀ i, lengthOf τ.val (D.arm i) = 1) (F : Stock G)
    (nn : ∀ z ∈ F, 0 ≤ z.2)
    (geo : ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf τ.val) z.1 = (dist z.1.src z.1.dst : ℝ)) :
    value F ≤ ∑ e, D.signedPrice τ f e * load F e := by
  rw [← interchange]
  induction F with
  | nil => rfl
  | cons z F ih =>
    have nz := nn z List.mem_cons_self
    have h : (dist z.1.src z.1.dst : ℝ) * z.2 ≤ pathLength (D.signedPrice τ f) z.1 * z.2 := by
      rcases nz.eq_or_lt with eq|pos
      · simp [← eq]
      · exact mul_le_mul_of_nonneg_right (D.signed_route one τ f priced _ (geo _ List.mem_cons_self pos)) nz
    exact add_le_add h (ih (fun z hz => nn z (List.mem_cons_of_mem _ hz))
      (fun z hz => geo z (List.mem_cons_of_mem _ hz)))

end
end Multiflow.DoubleClique.Island.FourFork
