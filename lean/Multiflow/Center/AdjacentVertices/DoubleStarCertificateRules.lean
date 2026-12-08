import Multiflow.Center.AdjacentVertices.DoubleStarCertificate
import Multiflow.Center.AdjacentVertices.DoubleStarBounds

namespace Multiflow.DoubleClique.DoubleStar
open Island

/-- The modification code from `scaledLocal` and its local labels. A split
uses the first label at the surviving center and ignores the second. -/
structure ExtensionTest where
  kind : ℕ
  first : Site 5 5
  second : Site 5 5

def testRules (p : List ℤ) : Certificate.Rules Row ExtensionTest where
  seeds := seeds p
  meet := rowMeet
  join := rowJoin
  parity := rowParity
  lower r t := lowerOption p r t.kind t.first t.second
  testOK _ t := named p t.first && named p t.second

/-- The restriction imposed on a possible exterior price by the actual
labels, local extensions, witness rows and boundary parity. -/
abbrev Compatible (p : List ℤ) (price : Row → ℤ) :=
  Certificate.Satisfies (testRules p) price (fun r => validRow p r = true)

theorem exclude_of_check (p : List ℤ) (trace : List (Certificate.Step ExtensionTest))
    (verified : Certificate.check (testRules p) trace = true) :
    ¬∃ price, Compatible p price := by
  rintro ⟨h,model⟩
  have := Certificate.sound _ trace _ _ model
  rw [verified] at this
  contradiction

end Multiflow.DoubleClique.DoubleStar
