import Multiflow.Existence.Splitting.DoubleCliqueSleeveTags
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport

/-! An off-half color share in an original optimum gives a tight grid
optimum on a strictly smaller tagged network. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

/-- The induction is needed only on the two integer tag choices of the
selected physical edge. Both preserve every ordinary degree. -/
def SmallerCorners (c : Fin G.nE → ℕ) (e : Fin G.nE) (k : ℕ) : Prop :=
  ∀ (red : Bool → Fin n) (blue : Bool → Fin m) (b : Bool),
    let H := tagNetwork e red blue
    let d := cornerCapacity c e b
    InnerEuler H d → ordinaryMass H d < ordinaryMass G c → GridOpt H d k

theorem majority_corner_of_optimum (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (positive : 0 < cutLength c e)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    (k : ℕ) (smaller : SmallerCorners c e k)
    (F : Stock G) (opt : Optimal G c F)
    (off : tagColorLoad F e (fun p => terminalBlue p.src) false ≠ 1/2) :
    ∃ f ∈ minimizers G c, ∃ (red : Bool → Fin n) (blue : Bool → Fin m) (b : Bool),
      let H := tagNetwork e red blue
      let d := cornerCapacity c e b
      TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2) ∧
      0 < tagColorLoad F e (fun p => terminalBlue p.src) (!b) ∧
      value F = pinnedCost c f ∧
      (2 < lengthOf (G := H) f.val ((leftActive b).natAdd G.nE) +
           lengthOf (G := H) f.val ((rightActive b).natAdd G.nE)) ∧
      ordinaryMass H d < ordinaryMass G c ∧ ∃ S : Stock H,
        Optimal H d S ∧ OnGrid k S ∧ value S = value F + 2 ∧
        value S = pinnedCost d (tagPin e red blue f) := by
  obtain ⟨f,hf,red,blue,priced,bank⟩ :=
    TagRewards.tags_of_positive_sleeve c hn hm e positive core
  have tight := tight_at_minimizer c (dual G) opt hf
  have full := full_of_positive_price (pinned_admissible f.val f.property) opt.1 tight priced
  have forward := reaches_tagged_at_bank c e unit red blue F opt.1 full f tight bank
  let colors : Route G → Bool := fun p => terminalBlue p.src
  let x := tagColorLoad F e colors false
  have lo := tagColorLoad_nonneg F opt.1.1 e colors false
  have bb := tagColorLoad_nonneg F opt.1.1 e colors true
  have total := tagColorLoad_add F e colors
  rw [full,unit,Nat.cast_one] at total
  obtain ⟨v,hv⟩ := pinnedCost_integer_of_euler c eu f
  have target : value F + 2 = ((v + 2 : ℕ) : ℝ) := by rw [tight,hv]; norm_num
  rw [target] at forward
  obtain ⟨b,maj,less,S,best,grid,attains⟩ :=
    grid_surgery_at_majority_corners c e unit ord eu red blue (dual _) (v+2) k (smaller red blue)
      (x := x) lo (by dsimp [x]; linarith) off forward
  have pos : 0 < tagColorLoad F e colors (!b) := by
    cases b <;> simp only [x,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false] at maj ⊢ <;> linarith
  have offset := TagRewards.bankShape_offset c e unit red blue f bank (if b then 1 else 0)
  have expensive := active_tags_expensive c e unit red blue b f priced offset
  rw [taggedPrice_corner] at offset
  have upper := weakDuality (pinned_admissible (tagPin e red blue f).val (tagPin e red blue f).property) best.1
  change value S ≤ pinnedCost (cornerCapacity c e b) (tagPin e red blue f) at upper
  have eq : value S = value F + 2 := by rw [← target] at attains; linarith
  exact ⟨f,hf,red,blue,b,bank,pos,tight,expensive,less,S,best,grid,eq,by linarith⟩

end Multiflow.DoubleClique.Island
