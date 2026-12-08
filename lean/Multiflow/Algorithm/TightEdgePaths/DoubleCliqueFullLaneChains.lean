import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Fin

/-! Bounded traversal of the disjoint open chains of a partial injection. -/
namespace Multiflow.DoubleClique.FullLaneChains

variable {α : Type*} (step : α → Option α)

def advance : ℕ → α → Option α
  | 0,a => some a
  | n+1,a => (advance n a).bind step

def Start (a : α) : Prop := ∀ u, step u ≠ some a

def InjectiveStep : Prop := ∀ {a b x}, step a = some x → step b = some x → a=b

private theorem first_step (n : ℕ) (a : α) :
    advance step (n+1) a = (step a).bind (advance step n) := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    change (advance step (n+1) a).bind step = _
    rw [ih]
    cases step a <;> rfl

private theorem gone (a : α) {i : ℕ} (h : advance step i a = none) (d : ℕ) :
    advance step (i+d) a = none := by
  induction d with
  | zero => exact h
  | succ d ih => simp [advance,ih]

/-- Meeting at any step forces the two unpaired starts and both step indices
to coincide. In particular, a chain started at an unpaired copy cannot
subsequently enter a closed cycle. -/
theorem meeting (inj : InjectiveStep step) {a b x : α} (na : Start step a) (nb : Start step b)
    {i j : ℕ} (left : advance step i a = some x) (right : advance step j b = some x) :
    a=b ∧ i=j := by
  induction i generalizing b j x with
  | zero =>
    change some a = some x at left
    cases left
    cases j with
    | zero => exact ⟨(Option.some.inj right).symm,rfl⟩
    | succ j =>
      obtain ⟨u,_,pu⟩ := Option.bind_eq_some_iff.mp right
      exact (na u pu).elim
  | succ i ih =>
    obtain ⟨u,hu,pu⟩ := Option.bind_eq_some_iff.mp left
    cases j with
    | zero =>
      change some b = some x at right
      cases right
      exact (nb u pu).elim
    | succ j =>
      obtain ⟨v,hv,pv⟩ := Option.bind_eq_some_iff.mp right
      have eq := inj pu pv
      subst v
      obtain ⟨ab,ij⟩ := ih nb hu hv
      exact ⟨ab,congrArg Nat.succ ij⟩

/-- The finite cardinality is sufficient fuel without any visited-token table. -/
theorem exhausted [Fintype α] (inj : InjectiveStep step) (a : α) (na : Start step a) :
    advance step (Fintype.card α) a = none := by
  by_contra live
  let M := Fintype.card α
  have has (i : Fin (M+1)) : (advance step i.val a).isSome := by
    cases h : advance step i.val a with
    | some x => rfl
    | none =>
      have late := gone step a h (M-i.val)
      rw [show i.val + (M-i.val)=M by have := i.isLt; omega] at late
      exact (live late).elim
  let get (i : Fin (M+1)) := (advance step i.val a).get (has i)
  have spec (i : Fin (M+1)) : advance step i.val a = some (get i) := (Option.some_get (has i)).symm
  have mono : Function.Injective get := by
    intro i j eq
    apply Fin.ext
    exact (meeting step inj na na (spec i) ((spec j).trans (congrArg some eq.symm))).2
  have impossible := Fintype.card_le_of_injective get mono
  simp only [Fintype.card_fin] at impossible
  omega

/-- An explicit list of copies in the open chain, including the initial copy.
Traversal stops as soon as there is no successor. -/
def trace : ℕ → α → List α
  | 0,_ => []
  | n+1,a => a :: (step a).elim [] (trace n)

theorem mem_trace (n : ℕ) (a x : α) :
    x ∈ trace step n a ↔ ∃ i < n, advance step i a = some x := by
  induction n generalizing a with
  | zero => simp [trace]
  | succ n ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl|rest
      · exact ⟨0,Nat.zero_lt_succ _,rfl⟩
      · cases head : step a with
        | none => simp [head] at rest
        | some b =>
          obtain ⟨i,bound,mark⟩ := (ih b).1 (by simpa only [head,Option.elim_some] using rest)
          exact ⟨i+1,Nat.succ_lt_succ bound,by simpa only [first_step,head,Option.bind_some] using mark⟩
    · rintro ⟨i,bound,mark⟩
      cases i with
      | zero =>
        change some a=some x at mark
        cases mark; exact List.mem_cons_self
      | succ i =>
        rw [first_step] at mark
        obtain ⟨b,head,rest⟩ := Option.bind_eq_some_iff.mp mark
        apply List.mem_cons_of_mem
        simpa only [head,Option.elim_some] using (ih b).2 ⟨i,Nat.lt_of_succ_lt_succ bound,rest⟩

/-- No copy can be read from two different initial full-lane shortcuts. -/
theorem disjoint (inj : InjectiveStep step) {a b : α} (na : Start step a) (nb : Start step b)
    (ne : a ≠ b) (n m : ℕ) {x : α} (ha : x ∈ trace step n a) (hb : x ∈ trace step m b) : False := by
  obtain ⟨i,_,hi⟩ := (mem_trace step n a x).1 ha
  obtain ⟨j,_,hj⟩ := (mem_trace step m b x).1 hb
  exact ne (meeting step inj na nb hi hj).1

private theorem nodup_of_indices (n : ℕ) (a : α)
    (unique : ∀ {i j x}, i<n → j<n → advance step i a=some x → advance step j a=some x → i=j) :
    (trace step n a).Nodup := by
  induction n generalizing a with
  | zero => simp [trace]
  | succ n ih =>
    cases h : step a with
    | none => simp [trace,h]
    | some b =>
      simp only [trace,h,Option.elim_some,List.nodup_cons]
      constructor
      · intro mem
        obtain ⟨j,bound,hit⟩ := (mem_trace step n b a).1 mem
        have same := unique (i:=0) (j:=j+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ bound) rfl
          (by simpa only [first_step,h,Option.bind_some] using hit)
        omega
      · apply ih
        intro i j x hi hj u v
        have eq := unique (i:=i+1) (j:=j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (by simpa only [first_step,h,Option.bind_some] using u)
          (by simpa only [first_step,h,Option.bind_some] using v)
        omega

theorem trace_nodup (inj : InjectiveStep step) (n : ℕ) (a : α) (na : Start step a) :
    (trace step n a).Nodup :=
  nodup_of_indices step n a fun _ _ left right => (meeting step inj na na left right).2

/-- Follow at most `n` transitions, retaining the final full copy. -/
def last : ℕ → α → α
  | 0,a => a
  | n+1,a => (step a).elim a (last n)

theorem last_spec (n : ℕ) (a : α) (stop : advance step n a=none) :
    step (last step n a)=none ∧ ∃ j<n, advance step j a=some (last step n a) := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    cases h : step a with
    | none => exact ⟨by simp [last,h],0,Nat.zero_lt_succ _,by simp [advance,last,h]⟩
    | some b =>
      rw [first_step,h] at stop
      obtain ⟨done,j,bnd,path⟩ := ih b stop
      exact ⟨by simpa only [last,h,Option.elim_some] using done,j+1,Nat.succ_lt_succ bnd,
        by simpa only [first_step,h,Option.bind_some,last,Option.elim_some] using path⟩

theorem advance_inverse (back : α → Option α) (inv : ∀ a b, step a=some b ↔ back b=some a)
    (n : ℕ) (a b : α) : advance step n a=some b ↔ advance back n b=some a := by
  induction n generalizing a b with
  | zero => simp [advance,eq_comm]
  | succ n ih =>
    rw [first_step,advance,Option.bind_eq_some_iff,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v,h,av⟩; exact ⟨v,(ih v b).mp av,(inv a v).mp h⟩
    · rintro ⟨v,av,h⟩; exact ⟨v,(inv a v).mpr h,(ih v b).mpr av⟩

/-- Every unmatched ending copy comes from a starting copy. Use the same
bounded traversal backwards to recover that start. -/
theorem ending_from_start [Fintype α] (back : α → Option α)
    (inv : ∀ a b, step a=some b ↔ back b=some a) (b : α) (stop : step b=none) :
    ∃ a, Start step a ∧ ∃ j < Fintype.card α, advance step j a=some b := by
  have one : InjectiveStep back := by
    intro u v x h k
    exact Option.some.inj (((inv x u).mpr h).symm.trans ((inv x v).mpr k))
  have nb : Start back b := by
    intro x h
    have bad := (inv b x).mpr h
    simp [stop] at bad
  let a := last back (Fintype.card α) b
  obtain ⟨done,j,lt,hit⟩ := last_spec back _ b (exhausted back one b nb)
  refine ⟨a,?_,j,lt,(advance_inverse step back inv j a b).mpr hit⟩
  intro u funneled
  have same := (inv u a).mp funneled
  change back a=none at done
  simp [done] at same

end Multiflow.DoubleClique.FullLaneChains
