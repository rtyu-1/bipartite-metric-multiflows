import Multiflow.Center.AdjacentVertices.DoubleStarBoundsMap
import Multiflow.Center.AdjacentVertices.DoubleStarNamedLaws
import Multiflow.Center.AdjacentVertices.DoubleStarPaletteNames

/-! Pull back the actual exterior price along a realization of the chosen
canonical names. All costs in the certificate use supported labels. -/
namespace Multiflow.DoubleClique.DoubleStar
open Island Island.SitePrice
variable {n m : ℕ}

private theorem zip_map_on {A B : Type*} (S : A → Prop) (f : A → B)
    (op : A → A → A) (op' : B → B → B)
    (law : ∀ u v, S u → S v → op' (f u) (f v) = f (op u v)) (x y : List A)
    (sx : ∀ z ∈ x, S z) (sy : ∀ z ∈ y, S z) :
    (x.map f).zipWith op' (y.map f) = (x.zipWith op y).map f := by
  induction x generalizing y with
  | nil => rfl
  | cons u x ih =>
    cases y with
    | nil => rfl
    | cons v y =>
      change _ :: _ = _ :: _
      rw [law u v (sx _ List.mem_cons_self) (sy _ List.mem_cons_self)]
      exact congrArg (_ :: ·) (ih y (fun z hz => sx z (List.mem_cons_of_mem _ hz))
        (fun z hz => sy z (List.mem_cons_of_mem _ hz)))

theorem namedLaws_of_interpretation {p : List ℤ} {decode : ℤ → Terminal n m}
    (F : Palette.Interpretation p decode) (bounds : ∀ z ∈ p, 0 < z.natAbs ∧ z.natAbs ≤ 5)
    (H : List (Site n m) → ℤ)
    (law : LocalLaws (p.map (fun j => natural (decode j))) H) :
    NamedLaws p (fun r => H (r.map F.site)) := by
  have pat : (p.map rootSite).map F.site = p.map (fun j => natural (decode j)) := by
    rw [List.map_map]
    exact List.map_congr_left fun z hz => F.root z hz
  rw [←pat] at law
  let S := (Palette.namesOf p).Supports
  have sc : S .center := trivial
  have sPat : ∀ z ∈ p.map rootSite, S z := fun z hz => Palette.named_support bounds (root_named hz)
  have sRow (r : Row) (hr : validRow p r = true) : ∀ z ∈ r, S z :=
    fun z hz => Palette.named_support bounds ((validRow_iff.mp hr).2 _ hz)
  have len (r : Row) (hr : validRow p r = true) :
      (r.map F.site).length = ((p.map rootSite).map F.site).length - 4 := by
    simpa using (validRow_iff.mp hr).1
  have par (r : Row) : rowParity (r.map F.site) = rowParity r := by
    unfold rowParity
    simp only [List.map_map]
    have e : (ExteriorPrice.midIndicator ∘ F.site) = ExteriorPrice.midIndicator :=
      funext F.parity
    rw [e]
  refine ⟨fun r hr => (law.parity _ (len r hr)).trans (congrArg (·%2) (par _)),?_,?_,?_⟩
  · intro r hr k u v su sv
    have le := law.glue _ (len r hr) k (F.site u) (F.site v)
    rw [extension_map F.site S F.center sc F.dist _ _ sPat (sRow r hr) k _ _
      (Palette.named_support bounds su) (Palette.named_support bounds sv)] at le
    exact le
  · intro z hz
    have mem : mapSeed F.site z ∈ seedsFor ((p.map rootSite).map F.site) := by
      rw [seedsFor_map F.site S F.dist _ sPat]
      exact List.mem_map.mpr ⟨z,hz,rfl⟩
    exact law.witnesses _ mem
  · intro x y hx hy
    have eqMeet := zip_map_on S F.site _ _ F.meet x y (sRow _ hx) (sRow _ hy)
    have eqJoin := zip_map_on S F.site _ _ F.join x y (sRow _ hx) (sRow _ hy)
    have eqReverse := zip_map_on S F.site _ _ F.join y x (sRow _ hy) (sRow _ hx)
    simpa only [rowMeet,rowJoin,eqMeet,eqJoin,eqReverse] using
      law.uncross _ _ (len _ hx) (len _ hy)

end Multiflow.DoubleClique.DoubleStar
