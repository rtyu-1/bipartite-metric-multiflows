import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeArmSupport

/-! The constant-query bridge endpoint classifier. A tight answer is represented
by `none`. A nontight answer supplies the two candidate labels of this color.
The trace records each augmentation actually queried. -/
namespace Multiflow.DoubleClique.Island.BridgeTightLabels

variable {A : Type} [DecidableEq A]

private def sample (query : A → Option (A × A)) : List A → Option (A × A) × List A
  | [] => (none,[])
  | t::ts =>
    match query t with
    | some p => (some p,[t])
    | none =>
      let result := sample query ts
      (result.1,t::result.2)

/-- Return the full list of tight labels in a single color and the list of
queries issued. Both phases query only members of the input color. -/
def classify (names : List A) (query : A → Option (A × A)) : List A × List A :=
  let first := sample query (names.take 3)
  match first.1 with
  | none => (names,first.2)
  | some (a,b) =>
    let check := [a,b].filter (fun z => decide (z ∈ names))
    (check.filter (fun t => (query t).isNone),first.2 ++ check)

omit [DecidableEq A] in
private theorem sample_trace (query : A → Option (A × A)) (xs : List A) :
    (sample query xs).2.Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons t xs ih =>
    cases h : query t with
    | none => simpa [sample,h] using ih.cons₂ t
    | some p => simp [sample,h]

omit [DecidableEq A] in
private theorem sample_none (query : A → Option (A × A)) (xs : List A)
    (empty : (sample query xs).1 = none) : ∀ t ∈ xs, query t = none := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    cases h : query t with
    | some p => simp [sample,h] at empty
    | none =>
      simp only [List.forall_mem_cons]
      exact ⟨h,ih (by simpa [sample,h] using empty)⟩

omit [DecidableEq A] in
private theorem sample_some (query : A → Option (A × A)) (xs : List A) (p : A × A)
    (found : (sample query xs).1 = some p) : ∃ t ∈ xs, query t = some p := by
  induction xs with
  | nil => simp [sample] at found
  | cons t ts ih =>
    cases h : query t with
    | some q =>
      have eq : q=p := by simpa [sample,h] using found
      exact ⟨t,List.mem_cons_self,eq ▸ h⟩
    | none =>
      obtain ⟨u,mem,eq⟩ := ih (by simpa [sample,h] using found)
      exact ⟨u,.tail _ mem,eq⟩

/-- Three initial tests and at most two candidate tests identify every tight
label, including an entire color when its three sampled labels are tight. -/
theorem classify_spec (names : List A) (distinct : names.Nodup) (query : A → Option (A × A))
    (P : A → Prop) (detect : ∀ t ∈ names, query t=none ↔ P t)
    (cover : ∀ t ∈ names, ∀ a b, query t=some (a,b) →
      ∀ z ∈ names, P z → z=a ∨ z=b) :
    (classify names query).2.length ≤ 5 ∧ (∀ t ∈ (classify names query).2, t ∈ names) ∧
      ∀ t, t ∈ (classify names query).1 ↔ t ∈ names ∧ P t := by
  let front := names.take 3
  have sub : front.Sublist names := List.take_sublist _ _
  have trace := sample_trace query front
  have bound : (sample query front).2.length ≤ 3 :=
    trace.length_le.trans (by simp [front])
  unfold classify
  dsimp only
  rw [show names.take 3 = front from rfl]
  cases h : (sample query front).1 with
  | none =>
    have all := sample_none query front h
    have every (t : A) (mem : t∈names) : P t := by
      by_cases small : names.length ≤ 3
      · have full : front=names := List.take_of_length_le small
        exact (detect t mem).mp (all t (full ▸ mem))
      by_contra notTight
      cases eq : query t with
      | none => exact notTight ((detect t mem).mp eq)
      | some pair =>
        rcases pair with ⟨a,b⟩
        have subset : front.toFinset ⊆ ({a,b} : Finset A) := by
          intro u hu
          obtain hu' := List.mem_toFinset.mp hu
          have un := sub.subset hu'
          simpa using cover t mem a b eq u un ((detect u un).mp (all u hu'))
        have len := Finset.card_le_card subset
        rw [List.toFinset_card_of_nodup (distinct.sublist sub), List.length_take] at len
        have two : ({a,b} : Finset A).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
    simp only [h]
    exact ⟨by omega,fun _ mem => sub.subset (trace.subset mem),fun t => ⟨fun mem => ⟨mem,every t mem⟩,And.left⟩⟩
  | some pair =>
    rcases pair with ⟨a,b⟩
    obtain ⟨u,hu,found⟩ := sample_some query front (a,b) h
    have includeLabel := cover u (sub.subset hu) a b found
    simp only [h,List.length_append,List.mem_append,List.mem_filter,decide_eq_true_eq,
      Option.isNone_iff_eq_none,List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨?_,?_,?_⟩
    · have len := List.length_filter_le (fun t => decide (t∈names)) [a,b]
      simp only [List.length_cons,List.length_nil] at len
      omega
    · exact fun _ mem => mem.elim (fun m => sub.subset (trace.subset m)) And.right
    · intro t
      constructor
      · rintro ⟨⟨_,mem⟩,eq⟩
        exact ⟨mem,(detect t mem).mp eq⟩
      · rintro ⟨mem,hp⟩
        exact ⟨⟨includeLabel t mem hp,mem⟩,(detect t mem).mpr hp⟩

end Multiflow.DoubleClique.Island.BridgeTightLabels
