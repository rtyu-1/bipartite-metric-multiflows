import Multiflow.Center.AdjacentVertices.DoubleStarPatternsTransport

/-! The repeated-label patterns of Lemma C.5 on actual terminals are represented in the finite table for Lemma C.6.
The completeness proof does not bound the number of terminals in the graph. -/
namespace Multiflow.DoubleClique.DoubleStarPatterns

def CompleteCells : Prop := ∀ l∈headers, ∀ d, d=3 ∨ d=4 →
  checkGrow (counts 0 0 l).1 (counts 0 0 l).2 d (good l)=true

theorem words_covered (cells : CompleteCells) {l h : List Int} (left : leftOK l=true)
    (right : farOK h=true) (llen : l.length=4) (hlen : h.length=3 ∨ h.length=4)
    (g : Grows 0 0 (l++h)) : hit l h=true := by
  obtain ⟨gl,gh⟩ := grows_append l h g
  have hdr := checkGrow_sound llen gl headers_checked
  have member : l∈headers := by simpa [left] using hdr
  have yes := checkGrow_sound rfl gh (cells l member h.length hlen)
  simpa [good,right] using yes

variable {n m : ℕ}

/-- The inverse naming maps the concrete representative back to the actual
ordered incidences. Its domain of injectivity is the set of named roots. -/
def Represents (r : Terminal n m) (w : List (Terminal n m)) (k : List Int) : Prop :=
  ∃ back : Int → Terminal n m, k.map back=w ∧
    (∀ i∈k, relative r (back i)=positive i) ∧ Set.InjOn back {i|i∈k}

private theorem physical_words (cells : CompleteCells) (r : Terminal n m) (l h : List (Terminal n m))
    (ln : l.length=4) (hn : h.length=3 ∨ h.length=4)
    (left : ∀ f : Terminal n m→Int, Set.InjOn f {i|i∈l++h} →
      (∀ i,positive (f i)=relative r i) → leftOK (l.map f)=true)
    (right : ∀ f : Terminal n m→Int, Set.InjOn f {i|i∈l++h} →
      (∀ i,positive (f i)=relative r i) → farOK (h.map f)=true) :
    ∃ (a b : Bool) (k : List Int), k∈representatives ∧ Represents r (orient a l++orient b h) k := by
  obtain ⟨f,named,injective,color⟩ := name_embedding (relative r) (l++h)
  have grows := scan_grows (relative r) ⟨[],[]⟩ (l++h)
  change Grows 0 0 (name (relative r) (l++h)) at grows
  rw [named,List.map_append] at grows
  have yes := words_covered cells (left f injective color) (right f injective color)
    (by simpa using ln) (by simpa using hn) grows
  exact transport_hit l h (relative r) r f injective color yes

private theorem root_shared (r : Terminal n m) {x : Terminal n m} (h : dist r x=2) :
    relative r x=true := by
  cases r <;> cases x <;> simp_all [dist,relative]

private theorem encodeLeft (r : Terminal n m) (u : Fin 3→Terminal n m)
    (normal : NaturalArmPattern r u) (same : dist r (u 0)=2) (h : List (Terminal n m))
    (f : Terminal n m→Int) (inj : Set.InjOn f {i|i∈[r,u 0,u 1,u 2]++h})
    (color : ∀ i,positive (f i)=relative r i) : leftOK ([r,u 0,u 1,u 2].map f)=true := by
  have valid := one_map f inj (relative r) positive color r (u 0) (u 1) (u 2)
    (by simp) (by simp) (by simp) (by simp)
  simp only [List.map_cons,List.map_nil,leftOK,color,relative,beq_self_eq_true,Bool.true_and]
  change (relative r (u 0) && oneOK positive (f r) (f (u 0)) (f (u 1)) (f (u 2)))=true
  rw [root_shared r same,valid,ok_of_natural r r u normal]
  rfl

theorem one_from_cells (cells : CompleteCells) {r : Terminal n m} (u : Fin 3→Terminal n m)
    (hu : NaturalArmPattern r u) (shared : dist r (u 0)=2) {s : Terminal n m}
    (v : Fin 3→Terminal n m) (hv : NaturalArmPattern s v) :
    ∃ (l h : Bool) (k : List Int), k∈representatives ∧
      Represents r (orderOne r (u 0) (u 1) (u 2) l ++ orderOne s (v 0) (v 1) (v 2) h) k := by
  apply physical_words cells r [r,u 0,u 1,u 2] [s,v 0,v 1,v 2] rfl (Or.inr rfl) (encodeLeft r u hu shared _)
  intro f inj color
  have valid := one_map f inj (relative r) positive color s (v 0) (v 1) (v 2)
    (by simp) (by simp) (by simp) (by simp)
  exact valid.trans (ok_of_natural r s v hv)

theorem two_from_cells (cells : CompleteCells) {r : Terminal n m} (u : Fin 3→Terminal n m)
    (hu : NaturalArmPattern r u) (shared : dist r (u 0)=2) (a b z : Terminal n m)
    (ab : a≠b) (az : a≠z) (bz : b≠z) (ca : a.isLeft=b.isLeft) (cz : a.isLeft=z.isLeft) :
    ∃ (l h : Bool) (k : List Int), k∈representatives ∧
      Represents r (orderOne r (u 0) (u 1) (u 2) l ++ orderTwo a b z h) k := by
  apply physical_words cells r [r,u 0,u 1,u 2] [a,b,z] rfl (Or.inl rfl) (encodeLeft r u hu shared _)
  intro f inj color
  have valid := two_map f inj (relative r) positive color a b z (by simp) (by simp) (by simp)
  apply valid.trans
  simp [twoOK,relative,ab,az,bz,←ca,←cz]

end Multiflow.DoubleClique.DoubleStarPatterns
