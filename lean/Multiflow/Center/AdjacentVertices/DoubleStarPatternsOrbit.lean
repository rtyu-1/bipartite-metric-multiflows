import Multiflow.Center.AdjacentVertices.DoubleStarPatternsCensus
import Multiflow.Center.AdjacentVertices.DoubleStarPatternsCoverage

/-! Uniqueness of the representative of an orbit. First-occurrence numbering
depends only on equality and color among the roots in the word. -/
namespace Multiflow.DoubleClique.DoubleStarPatterns
variable {α β : Type} [DecidableEq α] [DecidableEq β]

private def image (f : α→β) (s : Book α) : Book β := ⟨s.reds.map f,s.blues.map f⟩

private def Within (S : Set α) (s : Book α) : Prop :=
  (∀ a∈s.reds,a∈S) ∧ ∀ a∈s.blues,a∈S

private theorem within_add {S : Set α} {s : Book α} (hs : Within S s) (c : α→Bool) {a : α}
    (ha : a∈S) : Within S (s.add c a) := by
  cases h : c a <;> simp only [Book.add,h,Bool.false_eq_true,if_false,if_true]
  all_goals split
  all_goals first | exact hs | simp [Within,List.mem_append,List.mem_cons,List.not_mem_nil] at *; aesop

private theorem index_natural {S : Set α} (f : α→β) (inj : Set.InjOn f S) {a : α} (ha : a∈S)
    (xs : List α) (hs : ∀ z∈xs,z∈S) : (xs.map f).idxOf (f a)=xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have zz := hs z List.mem_cons_self
    have tail := ih (fun t ht => hs _ (List.mem_cons_of_mem _ ht))
    by_cases eq : z=a
    · subst z; simp
    · have un : f z≠f a := fun h => eq (inj zz ha h)
      simp [List.idxOf_cons,eq,un,Ne.symm eq,Ne.symm un,tail]

omit [DecidableEq α] [DecidableEq β] in
private theorem mem_natural {S : Set α} (f : α→β) (inj : Set.InjOn f S) {a : α} (ha : a∈S)
    (xs : List α) (hs : ∀ z∈xs,z∈S) : f a∈xs.map f ↔ a∈xs := by
  constructor
  · intro h; obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    exact (inj (hs z hz) ha eq) ▸ hz
  · exact List.mem_map_of_mem

private theorem scan_natural {S : Set α} (f : α→β) (inj : Set.InjOn f S) (c : α→Bool) (d : β→Bool)
    (color : ∀ a∈S,d (f a)=c a) (s : Book α) (hs : Within S s) (w : List α)
    (domain : ∀ a∈w,a∈S) : scan d (image f s) (w.map f) = scan c s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have ha := domain a List.mem_cons_self
    have add : (image f s).add d (f a)=image f (s.add c a) := by
      cases ca : c a
      · by_cases hb : a∈s.blues <;> simp [image,Book.add,color a ha,ca,mem_natural f inj ha _ hs.2,hb]
      · by_cases hr : a∈s.reds <;> simp [image,Book.add,color a ha,ca,mem_natural f inj ha _ hs.1,hr]
    simp only [List.map_cons,scan,Book.fee,color _ ha,image,index_natural f inj ha _ hs.1,
      index_natural f inj ha _ hs.2]
    congr 1
    change scan d ((image f s).add d (f a)) (w.map f) = _
    rw [add]
    exact ih _ (within_add hs c ha) (fun z hz => domain _ (List.mem_cons_of_mem _ hz))

private theorem name_natural {S : Set α} (f : α→β) (inj : Set.InjOn f S) (c : α→Bool) (d : β→Bool)
    (color : ∀ a∈S,d (f a)=c a) (w : List α) (domain : ∀ a∈w,a∈S) :
    name d (w.map f)=name c w :=
  scan_natural f inj c d color ⟨[],[]⟩ (by simp [Within]) w domain

theorem canonical_relabel (l h : List α) (f : α→β)
    (inj : Set.InjOn f {i|i∈l++h}) (c : α→Bool) (d : β→Bool)
    (color : ∀ i∈l++h,d (f i)=c i) :
    canonical d (l.map f) (h.map f) = canonical c l h := by
  have row (a b : Bool) : name d (orient a (l.map f) ++ orient b (h.map f))=
      name c (orient a l ++ orient b h) := by
    rw [orient_map,orient_map,←List.map_append]
    exact name_natural f inj c d color _ (by intro z hz; simpa [mem_orient] using hz)
  simp only [canonical,row]

omit [DecidableEq α] in
private theorem length_orient (s : Bool) (w : List α) : (orient s w).length=w.length := by
  match w with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_ =>
    cases s <;> rfl

omit [DecidableEq α] in
private theorem orient_twice (a b : Bool) (w : List α) : orient a (orient b w)=orient (xor a b) w := by
  match w with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_ =>
    cases a <;> cases b <;> rfl

theorem canonical_swaps (c : α→Bool) (l h : List α) (a b : Bool) :
    canonical c (orient a l) (orient b h) = canonical c l h := by
  cases a <;> cases b <;> simp [canonical,orient_twice,min_comm,min_left_comm,min_assoc]

variable {n m : Nat}

/-- Any listed key which relabels to the physical word has exactly the
physical pair's canonical value. Hence the covering key is unique. -/
theorem key_unique {k : List Int} (member : k∈representatives) (r : Terminal n m)
    (l h : List (Terminal n m)) (len : l.length=4) (a b : Bool)
    (rep : Represents r (orient a l ++ orient b h) k) :
    k=canonical (relative r) l h := by
  obtain ⟨back,word,color,inj⟩ := rep
  have leftLen : (orient a l).length=4 := (length_orient a l).trans len
  have ll : (k.take 4).map back=orient a l := by
    rw [List.map_take,word,←leftLen]; simp
  have rr : (k.drop 4).map back=orient b h := by
    rw [List.map_drop,word,←leftLen]; simp
  have tr := canonical_relabel (k.take 4) (k.drop 4) back (by simpa using inj)
    positive (relative r) (by simpa using color)
  rw [ll,rr,canonical_swaps] at tr
  exact ((representative_spec member).2.2).symm.trans tr.symm

end Multiflow.DoubleClique.DoubleStarPatterns
