import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPropagation

/-! Local costs and witness bounds in the adjacent-star comparison in Lemma C.6.
Distances here are in the doubled metric of the manuscript. Tripling
capacities makes a reduction from one to one third integral. -/
namespace Multiflow.DoubleClique.DoubleStar
open Island Island.SitePrice

variable {n m : ℕ}

abbrev Row := List (Site 5 5)

def rowMeet (x y : List (Site n m)) := x.zipWith meet y

def rowJoin (x y : List (Site n m)) := x.zipWith join y

def rowParity (x : List (Site n m)) : ℤ :=
  ((x.map Island.ExteriorPrice.midIndicator).sum % 2 : ℕ)

def fee (u : Site n m) (ports : List (Site n m)) : ℕ :=
  (ports.map (siteDist u)).sum

/-- Split the one-arm end at its three possible pairings. The other
star retains a free center. The split itself loses two units of reward. -/
def splitBill (root p q : Site n m) (other : List (Site n m))
    (pairing : ℕ) (u : Site n m) : ℕ :=
  let pair := match pairing with
    | 0 => siteDist u root + siteDist p q
    | 1 => siteDist u p + siteDist root q
    | _ => siteDist u q + siteDist root p
  6 + 3 * (fee u other + pair)

/-- Tripled local extension cost of the unsplit graph. Codes 1–3
reduce respectively its shared edge or one of the two left outer edges.
Codes 4–6 use the corresponding right incidence at a one-arm right end. -/
def keepBill (root : Site n m) (arms : List (Site n m))
    (p q : Site n m) (ports : List (Site n m)) (kind : ℕ) (u v : Site n m) : ℕ :=
  let cap := fun (i : ℕ) => if kind = i then 1 else 3
  let single := arms.length = 1
  let far := if single then
    (cap 5) * siteDist v (ports.getD 0 .center) + (cap 6) * siteDist v (ports.getD 1 .center)
    else 3 * fee v ports
  3 * (siteDist u root + fee v arms) +
    (if kind = 1 ∨ (single ∧ kind = 4) then 1 else 3) * siteDist u v +
    cap 2 * siteDist u p + cap 3 * siteDist u q + far

/-- A single extension, or a split extension together with its known loss,
in units of one third. In each split, `u` labels the surviving star center. -/
def scaledLocal (root : Site n m) (arms : List (Site n m)) (p q : Site n m)
    (ports : List (Site n m)) (kind : ℕ) (u v : Site n m) : ℕ :=
  if 7 ≤ kind ∧ kind ≤ 9 then splitBill root p q (arms ++ ports) (kind - 7) u
  else if 10 ≤ kind ∧ kind ≤ 12 ∧ arms.length = 1 then
    splitBill (arms.getD 0 .center) (ports.getD 0 .center) (ports.getD 1 .center)
      [root,p,q] (kind - 10) u
  else keepBill root arms p q ports kind u v

def witnessSeed (right : Bool) (shared p q : Site n m) (arms : List (Site n m)) :
    List (Site n m) × ℤ :=
  let pins := List.replicate (3 - arms.length) shared
  (if right then pins ++ [p,q] else [p,q] ++ pins, -2 - (fee shared arms : ℤ))

def oneArmSeeds (right : Bool) (root a b t : Site n m) (arms : List (Site n m)) :=
  [witnessSeed right root a a arms,
   witnessSeed right b root b arms,
   witnessSeed right t t root arms]

/-- The first four roots give the left arm and the three split nominations.
A one-arm right end supplies the same data. A two-arm right end supplies
its two arms and the third root exposed by splitting those arms together. -/
def seedsFor : List (Site n m) → List (List (Site n m) × ℤ)
  | [r,x,y,z,t,u,v,w] => oneArmSeeds false r x y z [t] ++ oneArmSeeds true t u v w [r]
  | [r,x,y,z,b,d,a] => oneArmSeeds false r x y z [b,d] ++ [([a,a,a],-6 - (siteDist r a : ℤ))]
  | _ => []

def rightArms (pat : List (Site n m)) :=
  if pat.length = 8 then [pat.getD 4 .center] else [pat.getD 4 .center, pat.getD 5 .center]

def extension (pat r : List (Site n m)) (kind : ℕ) (u v : Site n m) : ℕ :=
  scaledLocal (pat.getD 0 .center) (rightArms pat) (r.getD 0 .center) (r.getD 1 .center)
    (r.drop 2) kind u v

/-- The least integer of parity `p` whose triple is at least `b`. -/
def roundThird (p b : ℤ) : ℤ := p + 2*((b-3*p+5)/6)

theorem roundThird_le_iff (p b h : ℤ) (parity : h % 2 = p % 2) :
    roundThird p b ≤ h ↔ b ≤ 3*h := by
  unfold roundThird
  omega

/-- Positive signed names are red and negative signed names are blue.
Canonical patterns use magnitudes one through five. -/
def rootSite (a : ℤ) : Site 5 5 :=
  let i : Fin 5 := ⟨(a.natAbs - 1) % 5, Nat.mod_lt _ (by decide)⟩
  if a > 0 then .left i else .right i

/-- The restricted set of labels used by the finite check. Midpoints may
use any pair of roots that occur in the pattern. -/
def named (p : List ℤ) : Site 5 5 → Bool
  | .center => true
  | .left i => (p.map rootSite).contains (.left i)
  | .right j => (p.map rootSite).contains (.right j)
  | .midpoint i j => (p.map rootSite).contains (.left i) && (p.map rootSite).contains (.right j)

def validRow (p : List ℤ) (r : Row) : Bool :=
  decide (r.length = p.length - 4) && r.all (named p)

theorem root_named {p : List ℤ} {s : Site 5 5} (hs : s ∈ p.map rootSite) :
    named p s = true := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
  by_cases h : 0 < z
  · simp [rootSite,h,named]
    exact ⟨z,hz,by simp [rootSite,h]⟩
  · simp [rootSite,h,named]
    exact ⟨z,hz,by simp [rootSite,h]⟩

def seeds (p : List ℤ) : List (Row × ℤ) := seedsFor (p.map rootSite)

def lowerOption (p : List ℤ) (r : Row) (kind : ℕ) (u v : Site 5 5) : ℤ :=
  roundThird (rowParity r) (- (extension (p.map rootSite) r kind u v : ℤ))

/-- Inequalities furnished by gluing a local labeling to the exterior and
by restricting the split witnesses. The exterior also satisfies midpoint
parity and the meet/join inequality of Lemma 7.2 applied to exterior costs in Appendix C. -/
structure LocalLaws (pat : List (Site n m)) (H : List (Site n m) → ℤ) : Prop where
  parity : ∀ r, r.length = pat.length - 4 → H r % 2 = rowParity r % 2
  glue : ∀ r, r.length = pat.length - 4 → ∀ kind u v, -(extension pat r kind u v : ℤ) ≤ 3 * H r
  witnesses : ∀ z ∈ seedsFor pat, H z.1 ≤ z.2
  uncross : ∀ x y, x.length = pat.length - 4 → y.length = pat.length - 4 →
    2*H (rowMeet x y) + H (rowJoin x y) + H (rowJoin y x) ≤ 2*(H x + H y)

theorem lowerOption_sound {p : List ℤ} {H : Row → ℤ}
    (law : LocalLaws (p.map rootSite) H) (r : Row) (hr : r.length = p.length - 4)
    (kind : ℕ) (u v : Site 5 5) : lowerOption p r kind u v ≤ H r := by
  have h : r.length = (p.map rootSite).length - 4 := by simpa using hr
  exact (roundThird_le_iff _ _ _ (law.parity _ h)).2 (law.glue r h kind u v)

end Multiflow.DoubleClique.DoubleStar
