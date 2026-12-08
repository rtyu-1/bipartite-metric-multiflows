import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalBankRecords
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridCopies

/-! Expand integral doubled stocks into unit occurrences. The same
physical edge loads and geometric classifications survive expansion.
Their two physical sides admit a bijective half-unit matching. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Sewing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}

/-- On the original capacity scale the mass of each surviving local path
record is exactly one half. Repeated physical paths remain distinct. -/
def Atomic (D : LocalStocks G c) : Prop := ∀ r : D.Record, D.recordMass r = 1/2

private theorem atoms {H : Network n m} (F : Stock H) (grid : OnGrid 1 F) :
    ∃ T : Stock H, (∀ z ∈ T, z.2 = 1 ∧ ∃ w : ℝ, (z.1,w) ∈ F ∧ 0 < w) ∧
      ∀ e, load T e = load F e := by
  obtain ⟨R,support,test⟩ := copies_of_onGrid (by decide : 0 < 1) F grid
  refine ⟨R.map (fun p => (p,1)),?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact ⟨rfl,support p hp⟩
  · intro e
    have eq := test (fun p => if p.uses e then 1 else 0)
    simpa [load,List.map_map,Function.comp_def,mul_ite] using eq

theorem atomize (D : LocalStocks G c) (grid : ∀ U, OnGrid 1 (D.stock U)) (sat : D.Saturated sleeve x)
    (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r)) :
    ∃ E : LocalStocks G c, E.Atomic ∧ E.Saturated sleeve x ∧
      ∀ r : E.Record, SegmentClass c (E.islandSegment r) := by
  classical
  choose T supp loads using fun U => atoms (D.stock U) (grid U)
  let E : LocalStocks G c := {D with stock := T}
  refine ⟨E,?_,?_,?_⟩
  · rintro ⟨U,i⟩
    change ((T U).get i).2 / 2 = _
    rw [(supp U _ (List.get_mem _ _)).1]
  · refine ⟨fun U z hz => ?_,fun U j => ?_,fun U t => ?_⟩
    · have one := (supp U z hz).1
      linarith
    · exact (loads U j).le.trans (sat.cap U j)
    · change (∑ j ∈ Finset.univ.filter (fun j => physicalStub G U.val (D.label U) j = some t),
        load (T U) j) = _
      simp_rw [loads]
      exact sat.roots U t
  · rintro ⟨U,i⟩
    obtain ⟨_,w,mem,pos⟩ := supp U ((T U).get i) (List.get_mem _ _)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
    have cl := classify ⟨U,j⟩ (by change 0 < ((D.stock U).get j).2 / 2; rw [hj]; positivity)
    unfold islandSegment nativeSegment at cl ⊢
    simpa only [hj] using cl

theorem Atomic.end_mass {D : LocalStocks G c} (atom : D.Atomic) (a : D.End) :
    D.mass a = 1/2 := atom (D.recordOf a)

variable (D : LocalStocks G c) (atom : D.Atomic) (sat : D.Saturated sleeve x)

include atom sat in
private theorem fiber_card (k : Key (G := G) sleeve) :
    Fintype.card (D.Fiber sleeve good k false) = Fintype.card (D.Fiber sleeve good k true) := by
  have eq := (D.fiber_mass sleeve x good sat k false).trans (D.fiber_mass sleeve x good sat k true).symm
  simp only [atom.end_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
  have h : (Fintype.card (D.Fiber sleeve good k false) : ℝ) =
      (Fintype.card (D.Fiber sleeve good k true) : ℝ) := by linarith
  exact_mod_cast h

noncomputable def atomMates : D.Side sleeve good false ≃ D.Side sleeve good true :=
  Equiv.sigmaCongrRight (fun k => Fintype.equivOfCardEq (D.fiber_card (good := good) atom sat k))

private theorem mate_key (a : D.Side sleeve good false) : (D.atomMates (good := good) atom sat a).1 = a.1 := rfl

private noncomputable def transfer {A B : Type} (f : A ≃ B) (a : A) (b : B) : ℝ := by
  classical exact if f a = b then 1/2 else 0

private theorem transfer_row {A B : Type} [Fintype B] (f : A ≃ B) (a : A) :
    ∑ b, transfer f a b = 1/2 := by classical simp [transfer]

private theorem transfer_col {A B : Type} [Fintype A] (f : A ≃ B) (b : B) :
    ∑ a, transfer f a b = 1/2 := by
  classical
  simp [transfer,f.apply_eq_iff_eq_symm_apply]

private theorem transfer_cases {A B : Type} (f : A ≃ B) (a : A) (b : B) :
    transfer f a b = 0 ∨ transfer f a b = 1/2 := by unfold transfer; split <;> simp

noncomputable def atomicMatching : D.SleeveMatching sleeve x good := by
  let f : D.Side sleeve good false ≃ D.Side sleeve good true := D.atomMates (good := good) atom sat
  refine ⟨transfer f,fun a b => ?_,fun a => (transfer_row f a).trans (atom.end_mass _).symm,
    fun b => (transfer_col f b).trans (atom.end_mass _).symm,?_,?_⟩
  · rcases transfer_cases f a b with h|h <;> rw [h] <;> norm_num
  · intro a b ne
    unfold transfer
    exact if_neg (fun eq => ne ((D.mate_key (good := good) atom sat a).symm.trans (congrArg Sigma.fst eq)))
  · intro k
    rw [← D.fiber_mass sleeve x good sat k false]
    exact Finset.sum_congr rfl (fun a _ => (transfer_row f ⟨k,a⟩).trans (atom.end_mass _).symm)

theorem atomicMatching_traffic (a b : D.MarkedEnd sleeve) :
    let M := D.atomicMatching (good := good) atom sat
    M.traffic a b = 0 ∨ M.traffic a b = 1/2 := by
  unfold SleeveMatching.traffic
  obtain ⟨s,u⟩ := (D.allSleeveEndsEquiv sleeve good).symm a
  obtain ⟨t,v⟩ := (D.allSleeveEndsEquiv sleeve good).symm b
  cases s <;> cases t <;> first | exact Or.inl rfl | exact transfer_cases _ _ _

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
