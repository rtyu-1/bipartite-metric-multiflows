import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWeightedPackets
import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets

/-! Distribute a stock on four tags by route incidence, retaining all original charges. -/
namespace Multiflow.DoubleClique.Island.MixedTagPartition
open CornerPackets WeightedPackets
noncomputable section

variable {n m : ℕ} {H : Network n m}

structure Rows (S : Stock H) (tag : Bool → Bool → Fin H.nE) (share : Bool → ℝ) (k : ℕ) where
  p : Fin S.length → Route H
  plain : Fin S.length → ℝ
  part : Bool → Bool → Fin S.length → ℝ
  plainNN : ∀ i, 0 ≤ plain i
  partNN : ∀ g b i, 0 ≤ part g b i
  plainGrid : ∀ i, GridWeight k (plain i)
  partGrid : ∀ g b i, GridWeight k (part g b i)
  plainOK : ∀ i, 0<plain i → supported S (p i) ∧ ∀ g b, (p i).uses (tag g b)=false
  partOK : ∀ g b i, 0<part g b i → supported S (p i) ∧ (p i).uses (tag g b)=true
  mass : ∀ g b, ∑ i, part g b i=share b
  cost : ∀ f : Route H → ℝ,
    (∑ i, plain i*f (p i)) + (∑ i, part false false i*f (p i)) +
    (∑ i, part true false i*f (p i)) + (∑ i, part false true i*f (p i)) +
    (∑ i, part true true i*f (p i)) = eval S f

theorem partition (S : Stock H) (k : ℕ) (nn : ∀ z∈S, 0≤z.2) (grid : OnGrid k S)
    (tag : Bool → Bool → Fin H.nE) (share : Bool → ℝ) (sat : ∀ g b,load S (tag g b)=share b)
    (exclusive : ∀ p, supported S p → ∀ g a h b, p.uses (tag g a)=true →
      p.uses (tag h b)=true → (g,a)=(h,b)) : Nonempty (Rows S tag share k) := by
  classical
  let p := fun i : Fin S.length => (S.get i).1
  let w := fun i : Fin S.length => (S.get i).2
  let noneUsed := fun i => ∀ g b : Bool, (p i).uses (tag g b) = false
  let plain := fun i => if noneUsed i then w i else 0
  let part := fun g b i => if (p i).uses (tag g b) then w i else 0
  have W (i) : 0≤w i := nn _ (List.get_mem S i)
  have Q (i) : GridWeight k (w i) := grid _ (List.get_mem S i)
  have support (i) (pos : 0<w i) : supported S (p i) := ⟨w i,List.get_mem S i,pos⟩
  have sum_row (i) :
      plain i + part false false i + part true false i + part false true i + part true true i = w i := by
    by_cases h : 0 < w i
    · by_cases no : noneUsed i
      · simp [plain,part,no,no false false,no true false,no false true,no true true]
      · obtain ⟨g,b,used⟩ : ∃ g b, (p i).uses (tag g b)=true := by
          simpa only [noneUsed,not_forall,Bool.not_eq_false] using no
        have uniq (u a : Bool) (ne : (u,a)≠(g,b)) : (p i).uses (tag u a)=false :=
          Bool.eq_false_iff.mpr fun ht => ne (exclusive _ (support i h) u a g b ht used)
        cases g <;> cases b <;>
          simp [plain,part,no,used,uniq]
    · have zero : w i=0 := (le_of_not_gt h).antisymm (W i)
      simp [plain,part,zero]
  refine ⟨⟨p,plain,part,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i; dsimp [plain]; split <;> first | exact W i | rfl
  · intro g b i; dsimp [part]; split <;> first | exact W i | rfl
  · intro i; dsimp [plain]; split <;> first | exact Q i | exact zero_grid _
  · intro g b i; dsimp [part]; split <;> first | exact Q i | exact zero_grid _
  · intro i pos
    dsimp [plain] at pos
    split at pos
    · exact ⟨support i pos,by assumption⟩
    · exact (lt_irrefl _ pos).elim
  · intro g b i pos
    dsimp [part] at pos
    split at pos
    · exact ⟨support i pos,by assumption⟩
    · exact (lt_irrefl _ pos).elim
  · intro g b
    rw [←sat,load,←List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl
  · intro f
    rw [eval,←List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (by simpa only [add_mul] using congrArg (· * f (p i)) (sum_row i))
end
end Multiflow.DoubleClique.Island.MixedTagPartition
