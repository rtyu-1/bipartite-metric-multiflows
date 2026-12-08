import Multiflow.Center.AdjacentVertices.DoubleStarPatterns
import Multiflow.Center.AdjacentVertices.DoubleStarPatternsCensus
import Multiflow.Center.AdjacentVertices.DoubleStarCertificateAll
import Multiflow.Center.AdjacentVertices.DoubleStarNamedTransport

/-! Transfer the finite, kernel-checked contradiction to the actual names
of either star. Only the names present at the two stars must be distinct. -/
namespace Multiflow.DoubleClique.DoubleStar
open DoubleStarPatterns Island
variable {n m : ℕ}

private theorem exclude_represented (hn : 0<n) (hm : 0<m) (r : Terminal n m)
    (w : List (Terminal n m)) (k : List ℤ) (hk : k∈representatives)
    (rep : Represents r w k) (H : List (Site n m) → ℤ) (law : LocalLaws (w.map natural) H) : False := by
  obtain ⟨decode,word,color,inj⟩ := rep
  have bounds := name_bounds hk
  obtain ⟨F⟩ := Palette.interpret decode ⟨0,hn⟩ ⟨0,hm⟩ r.isLeft color inj bounds
  have eq : k.map (fun j => natural (decode j)) = w.map natural := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map natural) word
  rw [←eq] at law
  exact exclude_named k hk _ (namedLaws_of_interpretation F bounds H law)

/-- The adjacent one-arm case, for arbitrary terminal classes. -/
theorem exclude_one (hn : 0<n) (hm : 0<m) (r : Terminal n m)
    (u : Fin 3 → Terminal n m) (hu : NaturalArmPattern r u) (shared : dist r (u 0)=2)
    (s : Terminal n m) (v : Fin 3 → Terminal n m) (hv : NaturalArmPattern s v)
    (laws : ∀ l h : Bool, ∃ H, LocalLaws
      ((orderOne r (u 0) (u 1) (u 2) l ++ orderOne s (v 0) (v 1) (v 2) h).map natural) H) : False := by
  obtain ⟨l,h,k,hk,rep⟩ := cover_one u hu shared v hv
  obtain ⟨H,law⟩ := laws l h
  exact exclude_represented hn hm r _ k hk rep H law

/-- The opposite endpoint has two terminal arms. Their distinct, same-color
third root is supplied by the split witness. -/
theorem exclude_two (hn : 0<n) (hm : 0<m) (r : Terminal n m)
    (u : Fin 3 → Terminal n m) (hu : NaturalArmPattern r u) (shared : dist r (u 0)=2)
    (a b z : Terminal n m) (ab : a≠b) (az : a≠z) (bz : b≠z)
    (ca : a.isLeft=b.isLeft) (cz : a.isLeft=z.isLeft)
    (laws : ∀ l h : Bool, ∃ H, LocalLaws
      ((orderOne r (u 0) (u 1) (u 2) l ++ orderTwo a b z h).map natural) H) : False := by
  obtain ⟨l,h,k,hk,rep⟩ := cover_two u hu shared a b z ab az bz ca cz
  obtain ⟨H,law⟩ := laws l h
  exact exclude_represented hn hm r _ k hk rep H law

end Multiflow.DoubleClique.DoubleStar
