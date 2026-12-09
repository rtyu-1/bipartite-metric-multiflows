import Multiflow.Algorithm.Recursion.DoubleCliqueMixedTagLift

/-! Representative terminals and the two pure cuts of a positive unit edge. -/
namespace Multiflow.DoubleClique.Island.MixedTagLift

variable {n m : ℕ} {G : Network n m}

/-- On a pair of midpoints, use the other midpoint's owner in each available
color. The center cases already specify the owner and a freely chosen nonowner. -/
def OppositeOwners (red : Bool → Fin n) (blue : Bool → Fin m) : Site n m → Site n m → Prop
  | .midpoint a b,.midpoint d k =>
    (a≠d → red false=d ∧ red true=a) ∧ (b≠k → blue false=k ∧ blue true=b)
  | _,_ => True

private theorem representatives (hn : 2≤n) (hm : 2≤m) {u v : Site n m}
    (hu : CoreSite u) (hv : CoreSite v) (ne : u≠v) :
    ∃ (red : Bool → Fin n) (blue : Bool → Fin m), TagRewards.BankShape red blue u v ∧
      OppositeOwners red blue u v := by
  obtain ⟨r,s,shape⟩ := TagRewards.exists_bankShape hn hm hu hv ne
  cases shape with
  | centerLeft a b l t l' t' => exact ⟨r,s,.centerLeft a b l t l' t',trivial⟩
  | centerRight a b l t l' t' => exact ⟨r,s,.centerRight a b l t l' t',trivial⟩
  | twoMidpoints a d b k diff al dr bl kr =>
    let red := fun g : Bool => if a=d then r g else if g then a else d
    let blue := fun g : Bool => if b=k then s g else if g then b else k
    refine ⟨red,blue,.twoMidpoints a d b k diff ?_ ?_ ?_ ?_,?_⟩
    · by_cases h : a=d
      · simpa only [red,if_pos h] using al
      · simp [red,h,Ne.symm]
    · by_cases h : a=d <;> simp [red,h,dr]
    · by_cases h : b=k
      · simpa only [blue,if_pos h] using bl
      · simp [blue,h,Ne.symm]
    · by_cases h : b=k <;> simp [blue,h,kr]
    · constructor <;> intro h <;> simp [red,blue,h]

/-- Count the internal edges present after omitting edges of capacity zero. -/
noncomputable def positiveInternalCount (G : Network n m) (c : Fin G.nE → ℕ) : ℕ :=
  ordinaryMass G (fun j => if c j=0 then 0 else 1)

theorem pure_internal_count (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e=1)
    (ord : IsOrdinaryEdge G e) (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) :
    positiveInternalCount (tagNetwork e red blue) (cornerCapacity c e r) + 1 =
      positiveInternalCount G c := by
  let d := fun j => if c j=0 then 0 else 1
  have one : d e=1 := by simp [d,unit]
  have eq : (fun j => if cornerCapacity c e r j=0 then 0 else 1) = cornerCapacity d e r := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · by_cases h : i=e <;> simp [cornerCapacity,d,h]
    · simp only [cornerCapacity,Fin.addCases_right]
      cases r <;> fin_cases i <;> norm_num
  calc
    _ = ordinaryMass (tagNetwork e red blue) (cornerCapacity d e r) + 1 :=
      congrArg (fun t => ordinaryMass (tagNetwork e red blue) t + 1) eq
    _ = _ := by simpa only [one] using corner_ordinary_mass d e ord red blue r

/-- Lemma 6.1 starting with the potential and the original unit edge.
The same representatives work for every legal real share. At the two pure
shares the cut is inner Eulerian and has one fewer positive internal edge. -/
theorem exists_cutting_unit_edge (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e)
    (f : Pinned G) (hf : f ∈ minimizers G c) (priced : 0<lengthOf (G:=G) f.val e)
    (core : CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2)) :
    ∃ (red : Bool → Fin n) (blue : Bool → Fin m),
      TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2) ∧
      OppositeOwners red blue (f.val (G.edge e).1) (f.val (G.edge e).2) ∧
      (∀ r : Bool, InnerEuler (tagNetwork e red blue) (cornerCapacity c e r) ∧
        positiveInternalCount (tagNetwork e red blue) (cornerCapacity c e r)+1=positiveInternalCount G c) ∧
      ∀ x : ℝ, (∀ b : Bool, 0<(if b then 1-x else x) →
        TagColorAllowed b (f.val (G.edge e).1) (f.val (G.edge e).2)) →
      let W := 2 * pinnedCost c f
      2 * taggedPrice c e red blue (tagPin e red blue f) x = W + 4 ∧
      ((∃ F : Stock G, Optimal G c F ∧ tagColorLoad F e (fun p => terminalBlue p.src) false = x) ↔
        IsGreatest (doubledValues (tagNetwork e red blue) (tagCapacity c e x)) (W + 4)) ∧
      (∀ (k : ℕ) (S : Stock (tagNetwork e red blue)), (∀ z ∈ S, 0 ≤ z.2) →
        (∀ j, load S j ≤ tagCapacity c e x j) → 2 * value S = W + 4 → OnGrid k S →
        ∃ F : Stock G, Optimal G c F ∧ OnGrid k F ∧ 2 * value F = W ∧
          tagColorLoad F e (fun p => terminalBlue p.src) false = x) := by
  have ne : f.val (G.edge e).1 ≠ f.val (G.edge e).2 := by
    intro same
    simp [lengthOf,(siteDist_eq_zero _ _).2 same] at priced
  obtain ⟨red,blue,bank,owners⟩ := representatives hn hm core.1 core.2 ne
  refine ⟨red,blue,bank,owners,fun r => ⟨?_,pure_internal_count c e unit ord red blue r⟩,?_⟩
  · intro v away
    rw [corner_degree c e unit red blue r v away]
    exact eu v away
  · exact fun x legal => cutting_unit_edge c e unit ord f ((mem_minimizers c f).1 hf)
      red blue bank priced x legal

end Multiflow.DoubleClique.Island.MixedTagLift
