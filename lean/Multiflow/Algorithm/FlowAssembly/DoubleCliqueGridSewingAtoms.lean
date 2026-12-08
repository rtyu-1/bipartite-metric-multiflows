import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridSewingBudget
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridCopies

/-! Grid packets in the original capacity units of a component. Each atom
carries mass `1/k` through a particular physical port. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Sewing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}

/-- A row of the doubled component network has physical weight `w / 2`. -/
def PhysicalGrid {p q : ℕ} {H : Network p q} (k : ℕ) (F : Stock H) : Prop :=
  ∀ z ∈ F, ∃ j : ℕ, (k : ℝ) * (z.2 / 2) = j

def GridAtomic (D : LocalStocks G c) (k : ℕ) : Prop :=
  ∀ r : D.Record, D.recordMass r = 1 / (k : ℝ)

private theorem gridCopies {H : Network n m} {k : ℕ} (hk : 0 < k) (F : Stock H)
    (grid : PhysicalGrid k F) :
    ∃ T : Stock H, (∀ z ∈ T, z.2 = 2 / (k : ℝ) ∧ ∃ w : ℝ, (z.1,w) ∈ F ∧ 0 < w) ∧
      ∀ e, load T e = load F e := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  induction F with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons z F ih =>
    obtain ⟨T,support,loads⟩ := ih (fun a ha => grid a (List.mem_cons_of_mem _ ha))
    obtain ⟨j,hj⟩ := grid z List.mem_cons_self
    refine ⟨List.replicate j (z.1,2 / (k : ℝ)) ++ T,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with copied | tail
      · obtain ⟨nz,rfl⟩ := List.mem_replicate.mp copied
        have pos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero nz
        have hw := pos_of_mul_pos_right (hj.symm ▸ pos) kp.le
        exact ⟨rfl,z.2,List.mem_cons_self,by linarith⟩
      · obtain ⟨eq,w,mem,pos⟩ := support a tail
        exact ⟨eq,w,List.mem_cons_of_mem _ mem,pos⟩
    · intro e
      have mass : (j : ℝ) * (2 / (k : ℝ)) = z.2 := by
        rw [← hj]; field_simp
      simp only [load,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
        nsmul_eq_mul,List.map_cons,List.sum_cons] at loads ⊢
      rw [loads]
      by_cases h : z.1.uses e <;> simp [h,mass]

variable {k : ℕ}

theorem gridAtomize (D : LocalStocks G c) (hk : 0 < k) (grid : ∀ U, PhysicalGrid k (D.stock U)) (sat : D.Pooled sleeve x)
    (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r)) :
    ∃ E : LocalStocks G c, E.GridAtomic k ∧ E.Pooled sleeve x ∧
      ∀ r : E.Record, SegmentClass c (E.islandSegment r) := by
  classical
  choose T supp loads using fun U => gridCopies hk (D.stock U) (grid U)
  let E : LocalStocks G c := {D with stock := T}
  refine ⟨E,?_,?_,?_⟩
  · rintro ⟨U,i⟩
    change ((T U).get i).2 / 2 = _
    rw [(supp U _ (List.get_mem _ _)).1]; ring
  · refine ⟨fun U z hz => ?_,fun U => ?_⟩
    · rw [(supp U z hz).1]; positivity
    · have eq : E.copyUse U = D.copyUse U := by
        funext z
        rw [E.copyUse_eq,D.copyUse_eq]
        exact congrArg (· / 2) (loads U _)
      rw [eq]
      exact sat.loads U
  · rintro ⟨U,i⟩
    obtain ⟨_,w,mem,pos⟩ := supp U ((T U).get i) (List.get_mem _ _)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
    have cl := classify ⟨U,j⟩ (by change 0 < ((D.stock U).get j).2 / 2; rw [hj]; positivity)
    unfold islandSegment nativeSegment at cl ⊢
    simpa only [hj] using cl

theorem GridAtomic.end_mass {D : LocalStocks G c} (atom : D.GridAtomic k) (a : D.End) :
    D.mass a = 1 / (k : ℝ) := atom (D.recordOf a)

variable (D : LocalStocks G c) (hk : 0 < k) (atom : D.GridAtomic k) (sat : D.Pooled sleeve x)

include hk atom sat in
private theorem gridFiberCard (key : Key (G := G) sleeve) :
    Fintype.card (D.Fiber sleeve good key false) = Fintype.card (D.Fiber sleeve good key true) := by
  have eq := (D.pooled_fibers sat good key false).trans (D.pooled_fibers sat good key true).symm
  simp only [atom.end_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
  have h : (Fintype.card (D.Fiber sleeve good key false) : ℝ) =
      (Fintype.card (D.Fiber sleeve good key true) : ℝ) := by
    exact mul_right_cancel₀ (by positivity : (1 / (k : ℝ)) ≠ 0) eq
  exact_mod_cast h

noncomputable def gridMates : D.Side sleeve good false ≃ D.Side sleeve good true :=
  Equiv.sigmaCongrRight (fun k => Fintype.equivOfCardEq (D.gridFiberCard (good := good) hk atom sat k))

private theorem gridMateKey (a : D.Side sleeve good false) : (D.gridMates (good := good) hk atom sat a).1 = a.1 := rfl

private noncomputable def gridTransfer {A B : Type} (f : A ≃ B) (a : A) (b : B) : ℝ := by
  classical exact if f a = b then 1 / (k : ℝ) else 0

private theorem gridTransfer_row {A B : Type} [Fintype B] (f : A ≃ B) (a : A) :
    ∑ b, gridTransfer (k := k) f a b = 1 / (k : ℝ) := by classical simp [gridTransfer]

private theorem gridTransfer_col {A B : Type} [Fintype A] (f : A ≃ B) (b : B) :
    ∑ a, gridTransfer (k := k) f a b = 1 / (k : ℝ) := by
  classical
  simp [gridTransfer,f.apply_eq_iff_eq_symm_apply]

private theorem gridTransfer_cases {A B : Type} (f : A ≃ B) (a : A) (b : B) :
    gridTransfer (k := k) f a b = 0 ∨ gridTransfer (k := k) f a b = 1 / (k : ℝ) := by unfold gridTransfer; split <;> simp

noncomputable def gridMatching : D.SleeveMatching sleeve x good := by
  let f : D.Side sleeve good false ≃ D.Side sleeve good true := D.gridMates (good := good) hk atom sat
  refine ⟨gridTransfer (k := k) f,fun a b => ?_,fun a => (gridTransfer_row (k := k) f a).trans (atom.end_mass _).symm,
    fun b => (gridTransfer_col (k := k) f b).trans (atom.end_mass _).symm,?_,?_⟩
  · rcases gridTransfer_cases (k := k) f a b with h|h
    · simp [h]
    · rw [h]; positivity
  · intro a b ne
    unfold gridTransfer
    exact if_neg (fun eq => ne ((D.gridMateKey (good := good) hk atom sat a).symm.trans (congrArg Sigma.fst eq)))
  · intro key
    rw [← D.pooled_fibers sat good key false]
    exact Finset.sum_congr rfl (fun a _ => (gridTransfer_row (k := k) f ⟨key,a⟩).trans (atom.end_mass _).symm)

theorem gridMatching_traffic (a b : D.MarkedEnd sleeve) :
    let M := D.gridMatching (good := good) hk atom sat
    M.traffic a b = 0 ∨ M.traffic a b = 1 / (k : ℝ) := by
  unfold SleeveMatching.traffic
  obtain ⟨s,u⟩ := (D.allSleeveEndsEquiv sleeve good).symm a
  obtain ⟨t,v⟩ := (D.allSleeveEndsEquiv sleeve good).symm b
  cases s <;> cases t <;> first | exact Or.inl rfl | exact gridTransfer_cases _ _ _

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
