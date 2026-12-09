import Multiflow.Algorithm.Recursion.DoubleCliqueMixedTagPartition

/-! Match the two banks independently for each tag color and reconcile
their route charges with those of the original stock. -/
namespace Multiflow.DoubleClique.Island.MixedTagLedger
open WeightedPackets
noncomputable section
variable {n m : ℕ} {H : Network n m} {T A : Type*}

private theorem emit_pairs {I : Type*} [Fintype I] (k : ℕ) (u v : I → ℝ)
    (un : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i)
    (ug : ∀ i, GridWeight k (u i)) (vg : ∀ i, GridWeight k (v i))
    (mass : ∑ i, u i = ∑ i, v i) (cost : T → A → ℝ)
    (base : I → T → ℝ) (extra : T → ℝ)
    (active : ∀ i j, 0 < u i → 0 < v j →
      ∃ R : List A, ∀ t, (R.map (cost t)).sum ≤ base i t + base j t + extra t) :
    ∃ F : List (A × ℝ), (∀ a ∈ F, 0 ≤ a.2) ∧ (∀ a ∈ F, GridWeight k a.2) ∧
      ∀ t, eval F (cost t) ≤
      (∑ i, u i * base i t) + (∑ i, v i * base i t) + (∑ i, u i) * extra t := by
  classical
  obtain ⟨w,nn,grid,row,col⟩ := couple k u v un vn mass ug vg
  let budget (ij : I × I) (t : T) := base ij.1 t + base ij.2 t + extra t
  have positive (z : I × I) (h : 0 < w z.1 z.2) : 0 < u z.1 ∧ 0 < v z.2 := by
    constructor
    · rw [←row]
      exact h.trans_le (Finset.single_le_sum (fun j _ => nn z.1 j) (Finset.mem_univ z.2))
    · rw [←col]
      exact h.trans_le (Finset.single_le_sum (fun i _ => nn i z.2) (Finset.mem_univ z.1))
  obtain ⟨F,pos,quant,fit⟩ := emit k (fun z : I × I => w z.1 z.2) (fun _ => nn ..) (fun _ => grid ..)
    cost budget (fun z h => active z.1 z.2 (positive z h).1 (positive z h).2)
  refine ⟨F,pos,quant,fun t => (fit t).trans_eq ?_⟩
  rw [Fintype.sum_prod_type]
  exact paired_budget w u v (fun i => base i t) (fun i => base i t) (extra t) row col

/-- Plain paths are emitted directly. For each color the positive masses
on the two banks are coupled exactly, while preserving a common grid.
All linear charges are tested on a single output stock. -/
theorem reconcile (S : Stock H) (k : ℕ) (nn : ∀ z∈S, 0≤z.2) (grid : OnGrid k S)
    (tag : Bool → Bool → Fin H.nE) (share : Bool → ℝ)
    (sat : ∀ g col, load S (tag g col) = share col)
    (exclusive : ∀ p, CornerPackets.supported S p → ∀ g a h b,
      p.uses (tag g a) = true → p.uses (tag h b) = true → (g,a) = (h,b))
    (cost : T → A → ℝ) (base : T → Route H → ℝ) (extra : Bool → T → ℝ)
    (plain : ∀ p, CornerPackets.supported S p → (∀ g col, p.uses (tag g col) = false) →
      ∃ R : List A, ∀ t, (R.map (cost t)).sum ≤ base t p)
    (pair : ∀ col (p : Bool → Route H), (∀ g, CornerPackets.supported S (p g)) →
      (∀ g, (p g).uses (tag g col) = true) →
      ∃ R : List A, ∀ t, (R.map (cost t)).sum ≤ base t (p false) + base t (p true) + extra col t) :
    ∃ F : List (A × ℝ), (∀ z∈F, 0 ≤ z.2) ∧ (∀ z∈F, GridWeight k z.2) ∧
      ∀ t, eval F (cost t) ≤ eval S (base t) + share false * extra false t + share true * extra true t := by
  classical
  obtain ⟨q⟩ := MixedTagPartition.partition S k nn grid tag share sat exclusive
  obtain ⟨U,un,ug,up⟩ := emit k q.plain q.plainNN q.plainGrid cost (fun i t => base t (q.p i))
    (fun i hi => plain _ (q.plainOK i hi).1 (q.plainOK i hi).2)
  have color (c : Bool) :
      ∃ F : List (A × ℝ), (∀ z∈F, 0 ≤ z.2) ∧ (∀ z∈F, GridWeight k z.2) ∧
        ∀ t, eval F (cost t) ≤ (∑ i, q.part false c i * base t (q.p i)) +
          (∑ i, q.part true c i * base t (q.p i)) + share c * extra c t := by
    have packets (i j) (hi : 0 < q.part false c i) (hj : 0 < q.part true c j) :
        ∃ R : List A, ∀ t, (R.map (cost t)).sum ≤ base t (q.p i) + base t (q.p j) + extra c t := by
      let path (g : Bool) : Route H := if g then q.p j else q.p i
      have ci := q.partOK false c i hi
      have cj := q.partOK true c j hj
      exact pair c path (fun g => by cases g <;> first | exact ci.1 | exact cj.1)
        (fun g => by cases g <;> first | exact ci.2 | exact cj.2)
    have matched := emit_pairs k (q.part false c) (q.part true c)
      (q.partNN false c) (q.partNN true c) (q.partGrid false c) (q.partGrid true c)
      ((q.mass false c).trans (q.mass true c).symm) cost (fun i t => base t (q.p i)) (extra c) packets
    simpa only [q.mass] using matched
  obtain ⟨L,ln,lg,lp⟩ := color false
  obtain ⟨V,vn,vg,vp⟩ := color true
  refine ⟨U ++ L ++ V,?_,?_,?_⟩
  · intro z h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact un _ h
      · exact ln _ h
    · exact vn _ h
  · intro z h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ug _ h
      · exact lg _ h
    · exact vg _ h
  · intro t
    rw [eval_append,eval_append,← q.cost (base t)]
    linarith only [up t,lp t,vp t]

end
end Multiflow.DoubleClique.Island.MixedTagLedger
