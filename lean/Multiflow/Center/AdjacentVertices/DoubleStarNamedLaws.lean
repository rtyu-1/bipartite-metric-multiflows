import Multiflow.Center.AdjacentVertices.DoubleStarBounds
import Multiflow.Center.AdjacentVertices.DoubleStarPalette

/-! The certificate operates entirely on rows of the right arity whose root
names occur in the two-star pattern. These rows are closed under the two
uncrossing operations. -/
namespace Multiflow.DoubleClique.DoubleStar
open Island Island.SitePrice

theorem validRow_iff {p : List ℤ} {r : Row} :
    validRow p r = true ↔ r.length = p.length - 4 ∧ ∀ z ∈ r, named p z = true := by
  simp [validRow]

private def namedSet (p : List ℤ) : Palette.Names 5 5 :=
  ⟨{i | named p (.left i) = true}, {j | named p (.right j) = true}⟩

private theorem named_iff (p : List ℤ) (s : Site 5 5) :
    named p s = true ↔ (namedSet p).Supports s := by
  cases s <;> simp [namedSet,Palette.Names.Supports,named]

private theorem from_zip {A B C : Type*} (op : A → B → C) (x : List A) (y : List B)
    {z : C} (hz : z ∈ x.zipWith op y) : ∃ u ∈ x, ∃ v ∈ y, op u v = z := by
  induction x generalizing y with
  | nil => simp at hz
  | cons u xs ih =>
    cases y with
    | nil => simp at hz
    | cons v ys =>
      rcases List.mem_cons.mp hz with rfl|mem
      · exact ⟨u,List.mem_cons_self,v,List.mem_cons_self,rfl⟩
      · obtain ⟨a,ha,b,hb,eq⟩ := ih ys mem
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,eq⟩

private theorem zip_valid (p : List ℤ) (op : Site 5 5 → Site 5 5 → Site 5 5)
    (closed : ∀ x y, (namedSet p).Supports x → (namedSet p).Supports y → (namedSet p).Supports (op x y))
    (x y : Row) (hx : validRow p x = true) (hy : validRow p y = true) :
    validRow p (x.zipWith op y) = true := by
  obtain ⟨xl,allx⟩ := validRow_iff.mp hx
  obtain ⟨yl,ally⟩ := validRow_iff.mp hy
  refine validRow_iff.mpr ⟨by simp [xl,yl],?_⟩
  intro z hz
  obtain ⟨u,hu,v,hv,e⟩ := from_zip op x y hz
  exact (named_iff p z).2 (e ▸ closed u v ((named_iff ..).1 (allx u hu)) ((named_iff ..).1 (ally v hv)))

theorem validMeet (p : List ℤ) (x y : Row) (hx : validRow p x = true) (hy : validRow p y = true) :
    validRow p (rowMeet x y) = true :=
  zip_valid p _ (Palette.meet_supported _) x y hx hy

theorem validJoin (p : List ℤ) (x y : Row) (hx : validRow p x = true) (hy : validRow p y = true) :
    validRow p (rowJoin x y) = true :=
  zip_valid p _ (Palette.join_supported _) x y hx hy

private theorem seeds_shape {n m : ℕ} (pat : List (Site n m)) :
    ∀ z ∈ seedsFor pat, z.1.length = pat.length - 4 ∧ ∀ s ∈ z.1, s ∈ pat := by
  rcases pat with _|⟨r,l⟩; · simp [seedsFor]
  rcases l with _|⟨x,l⟩; · simp [seedsFor]
  rcases l with _|⟨y,l⟩; · simp [seedsFor]
  rcases l with _|⟨z,l⟩; · simp [seedsFor]
  rcases l with _|⟨t,l⟩; · simp [seedsFor]
  rcases l with _|⟨u,l⟩; · simp [seedsFor]
  rcases l with _|⟨v,l⟩; · simp [seedsFor]
  rcases l with _|⟨w,l⟩
  · simp [seedsFor,oneArmSeeds,witnessSeed,List.replicate_succ]
  · rcases l with _|⟨_,_⟩ <;> simp [seedsFor,oneArmSeeds,witnessSeed,List.replicate_succ]

theorem validSeed (p : List ℤ) (z) (hz : z ∈ seeds p) : validRow p z.1 = true := by
  obtain ⟨sz,supp⟩ := seeds_shape _ z hz
  exact validRow_iff.mpr ⟨by simpa using sz,fun s hs => root_named (supp s hs)⟩

/-- On unnamed sites the certificate asks for no inequalities. -/
structure NamedLaws (p : List ℤ) (H : Row → ℤ) : Prop where
  parity : ∀ r, validRow p r = true → H r % 2 = rowParity r % 2
  glue : ∀ r, validRow p r = true → ∀ k u v, named p u = true → named p v = true →
    -(extension (p.map rootSite) r k u v : ℤ) ≤ 3 * H r
  witnesses : ∀ z ∈ seeds p, H z.1 ≤ z.2
  uncross : ∀ x y, validRow p x = true → validRow p y = true →
    2*H (rowMeet x y) + H (rowJoin x y) + H (rowJoin y x) ≤ 2*(H x + H y)

end Multiflow.DoubleClique.DoubleStar
