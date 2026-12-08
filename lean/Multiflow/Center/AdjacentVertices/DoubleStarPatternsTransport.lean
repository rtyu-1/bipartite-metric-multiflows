import Multiflow.Center.AdjacentVertices.DoubleStarPatternsCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Transfer of first-occurrence numbering to the actual terminal labels,
including the order of the shared edge and the two exterior ports. -/
namespace Multiflow.DoubleClique.DoubleStarPatterns
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem name_embedding (c : α→Bool) (w : List α) :
    ∃ f : α→Int, name c w=w.map f ∧ Set.InjOn f {a | a∈w} ∧ ∀ a,positive (f a)=c a :=
  ⟨_,scan_map c _ w,read_injective c _ w,Book.fee_color c _⟩

private theorem mapped_eq {S : Set α} {f : α→β} (inj : Set.InjOn f S)
    (a b : α) (ha : a∈S) (hb : b∈S) : (f a == f b) = (a == b) := by
  by_cases q : a=b
  · simp [q]
  · have h : f a≠f b := fun e => q (inj ha hb e)
    simp [h,q]

theorem one_map {S : Set α} (f : α→β) (inj : Set.InjOn f S) (c : α→Bool) (d : β→Bool)
    (color : ∀ a,d (f a)=c a) (r x y z : α) (hr : r∈S) (hx : x∈S) (hy : y∈S) (hz : z∈S) :
    oneOK d (f r) (f x) (f y) (f z) = oneOK c r x y z := by
  simp only [oneOK,pairOK,bne,color,mapped_eq inj _ _ hr hx,mapped_eq inj _ _ hr hy,
    mapped_eq inj _ _ hr hz,mapped_eq inj _ _ hx hy,mapped_eq inj _ _ hx hz,mapped_eq inj _ _ hy hz]

def twoOK (c : α→Bool) (a b z : α) : Bool :=
  (c a == c b) && (c a == c z) && (a != b) && (a != z) && (b != z)

theorem two_map {S : Set α} (f : α→β) (inj : Set.InjOn f S) (c : α→Bool) (d : β→Bool)
    (color : ∀ a,d (f a)=c a) (a b z : α) (ha : a∈S) (hb : b∈S) (hz : z∈S) :
    twoOK d (f a) (f b) (f z) = twoOK c a b z := by
  simp only [twoOK,bne,color,mapped_eq inj _ _ ha hb,mapped_eq inj _ _ ha hz,mapped_eq inj _ _ hb hz]

omit [DecidableEq α] [DecidableEq β] in
theorem orient_map (f : α→β) (swap : Bool) (xs : List α) :
    orient swap (xs.map f)=(orient swap xs).map f := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_ =>
    cases swap <;> rfl

omit [DecidableEq α] in
theorem mem_orient (swap : Bool) (xs : List α) (a : α) :
    a∈orient swap xs ↔ a∈xs := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_ =>
    cases swap <;> simp [orient,orderOne,orderTwo] <;> tauto

omit [DecidableEq α] in
theorem restore_word (c : α→Bool) (w : List α) (base : α) (f : α→Int)
    (inj : Set.InjOn f {a|a∈w}) (color : ∀ a,positive (f a)=c a) :
    ∃ back : Int→α, (w.map f).map back=w ∧
      (∀ i∈w.map f,c (back i)=positive i) ∧ Set.InjOn back {i|i∈w.map f} := by
  classical
  let back i := if h : ∃ a∈w, f a=i then h.choose else base
  have inv (a : α) (ha : a∈w) : back (f a)=a := by
    have h : ∃ b∈w, f b=f a := ⟨a,ha,rfl⟩
    exact (dif_pos h).trans (inj h.choose_spec.1 ha h.choose_spec.2)
  refine ⟨back,?_,?_,?_⟩
  · simp only [List.map_map]
    conv_rhs => rw [←List.map_id w]
    exact List.map_congr_left fun a ha => inv a ha
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    rw [inv a ha,color]
  · intro i hi j hj h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    rw [inv a ha,inv b hb] at h
    rw [h]

omit [DecidableEq α] in
/-- An accepted signed orbit supplies a genuine inverse map on all named
roots, color-preserving relative to the color of the left terminal. -/
theorem transport_hit (l h : List α) (c : α→Bool) (base : α) (f : α→Int)
    (inj : Set.InjOn f {a|a∈l++h}) (color : ∀ a,positive (f a)=c a)
    (hitOK : hit (l.map f) (h.map f)=true) :
    ∃ (a b : Bool) (k : List Int), k∈representatives ∧ ∃ back : Int→α,
      k.map back=orient a l++orient b h ∧ (∀ i∈k,c (back i)=positive i) ∧ Set.InjOn back {i|i∈k} := by
  obtain ⟨a,b,mem⟩ := hit_sound _ _ hitOK
  let w := orient a l ++ orient b h
  have members (z : α) : z∈w ↔ z∈l++h := by simp [w,mem_orient]
  rw [orient_map,orient_map,←List.map_append] at mem
  obtain ⟨g,gw,gi,gc⟩ := name_embedding positive (w.map f)
  change name positive (w.map f)∈representatives at mem
  rw [gw,List.map_map] at mem
  have inj' : Set.InjOn (g ∘ f) {z|z∈w} := by
    intro x hx y hy eq
    exact inj ((members _).mp hx) ((members _).mp hy)
      (gi (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) eq)
  exact ⟨a,b,w.map (g ∘ f),mem,restore_word c w base (g ∘ f) inj' (fun z => (gc _).trans (color z))⟩

variable {n m : ℕ}

private theorem same_info {r x : Terminal n m} (h : dist r x=2) :
    r≠x ∧ r.isLeft=x.isLeft := by
  cases r <;> cases x <;> simp_all [dist]

private theorem other_info {r x : Terminal n m} (h : dist r x=1) :
    r≠x ∧ r.isLeft=(!x.isLeft) := by
  cases r <;> cases x <;> simp_all [dist] <;> split at h <;> simp_all

def relative (r x : Terminal n m) : Bool := x.isLeft == r.isLeft

private theorem relative_same (r : Terminal n m) {s x : Terminal n m} (d : dist s x=2) :
    relative r s=relative r x := by simp [relative,(same_info d).2]

private theorem relative_other (r : Terminal n m) {s x : Terminal n m} (d : dist s x=1) :
    relative r s=(!relative r x) := by
  have h := (other_info d).2
  unfold relative; rw [h]; cases x.isLeft <;> cases r.isLeft <;> rfl

theorem ok_of_natural (r s : Terminal n m) (u : Fin 3→Terminal n m) (hu : NaturalArmPattern s u) :
    oneOK (relative r) s (u 0) (u 1) (u 2)=true := by
  cases hu with
  | aaa a d labels =>
    rw [labels,labels,labels]
    simp [oneOK,pairOK,(same_info d).1,relative_same r d]
  | aab a b k sa sb one rest =>
    have da := relative_same r sa
    have db := relative_other r sb
    have ne : a≠b := by intro eq; rw [←eq,sa] at sb; contradiction
    fin_cases k
    all_goals simp_all [oneOK,pairOK,rest,one,(same_info sa).1,(other_info sb).1,ne,Ne.symm ne]
  | abb a b d k sa sb sd bd one next last =>
    have da := relative_same r sa
    have db := relative_other r sb
    have dd := relative_other r sd
    have ab : a≠b := by intro eq; rw [←eq,sa] at sb; contradiction
    have ad : a≠d := by intro eq; rw [←eq,sa] at sd; contradiction
    fin_cases k
    all_goals norm_num at next last
    all_goals simp_all [oneOK,pairOK,(same_info sa).1,(other_info sb).1,(other_info sd).1,
      ab,ad,bd,Ne.symm ab,Ne.symm ad,Ne.symm bd]

end Multiflow.DoubleClique.DoubleStarPatterns
