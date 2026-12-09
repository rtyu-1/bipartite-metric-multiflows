import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerVisits
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourDestinations
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourPairedNominations
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalCornerAverage

/-! The two true-arm turns are paths in a single stock on the original
network. Each path sees its local ordinary socket in the near corner and
the same original gate in the far corner. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour.PairedGates

noncomputable section
open CenterSplit Mixed PhysicalCorner
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {e : Fin B.G.nE} (P : PairedGates B e)

private theorem between_at_port {v : Fin B.G.nV} {D : FourFork B.G B.c v}
    {s t b : Terminal n m} (N : Nominations D (terminalCeiling B.G B.c) s t b)
    {F : Stock B.G} (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (table : GateMidpoint F (ports D)) (z : Route B.G × ℝ) (member : z∈F) (pos : 0<z.2)
    (j : Bool) (i : Fin 2) (k : Bool)
    (seen : D.neighbor (i,k) ∈ B.G.terminal z.1.src :: z.1.steps.map Prod.snd) :
    between z.1 ((N.pin j).val (port D i k)) := by
  have h := tight_survivor_visit D B.one F valid table.routing _ _ _ _ table.mainLeft.le
    table.armRight.le table.mainRight.le table.armLeft.le (N.pin j)
    ((N.tight j).trans ((ceiling_iff_saturated valid).mpr sat).symm) z member pos _
    (D.away (i,k)) seen
  change siteDist _ _ + siteDist _ _ = siteDist (natural z.1.src) (natural z.1.dst)
  rwa [natural_distance]

private theorem visited_join {p : Route B.G} {x y : Fin B.G.nV} {a : Fin B.G.nE}
    (edge : B.G.Joins a x y) (used : p.uses a=true) :
    x ∈ B.G.terminal p.src :: p.steps.map Prod.snd ∧
    y ∈ B.G.terminal p.src :: p.steps.map Prod.snd := by
  have both := endpoints_visited _ p.walksTo (List.contains_iff_mem.mp used)
  rcases edge with h|h
  · simpa only [h] using both
  · simpa only [h] using both.symm

/-- The two local half-unit turns give distinct nominations, while the
opposite gate sees exactly these same original paths and true endpoints. -/
theorem incompatible_midpoint {s t : Terminal n m}
    (N : Nominations (P.fork false) (terminalCeiling B.G B.c) s t (P.protectedRoot false))
    (M : Nominations (P.fork true) (terminalCeiling B.G B.c) t s (P.protectedRoot true))
    (st : dist s t=2) (sb : dist s (P.protectedRoot false)=1)
    (td : dist t (P.protectedRoot true)=1) {F : Stock B.G}
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (tables : ∀ b, GateMidpoint F (ports (P.fork b))) : False := by
  let D := P.fork false
  let k (i : Bool) : Fin 4 := if i then 3 else 1
  have acts (i : Bool) : 0 < mass F (ports D) 2 (k i) := by
    cases i
    · have h := (tables false).armLeft
      change 0 < mass F (ports (P.fork false)) 2 1
      rw [h]
      norm_num
    · have h := (tables false).armRight
      change 0 < mass F (ports (P.fork false)) 2 3
      rw [h]
      norm_num
  choose z member pos arm leg using fun i => positive_turn F (ports D) 2 (k i) valid.1 (acts i)
  have root (i) : P.protectedRoot false = (z i).1.src ∨ P.protectedRoot false = (z i).1.dst :=
    end_of_used_arm _ ((P.arm false) ▸ D.joined (1,false)) (arm i)
  apply N.incompatible_visits M st sb td (fun i => (z i).1) root
    (fun i => sat.2 _ (member i) (pos i))
  · intro i
    apply between_at_port N valid sat (tables false) (z i) (member i) (pos i)
    have seen := (visited_join ((ports D).joins (k i)) (leg i)).2
    cases i <;> exact seen
  · intro i j
    apply between_at_port M valid sat (tables true) (z i) (member i) (pos i)
    rw [P.opposite_gate]
    exact (visited_join (D.joined (1,false)) (arm i)).1

include P in
/-- There cannot be an ordinary slack-one price-four edge equipped with
its two physically oriented endpoint forks. -/
theorem exclude_price_four (dual : ∀ H : Network n m, PinnedDuality H) (oe : IsOrdinaryEdge B.G e)
    (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    (four : price f e=4) : False := by
  obtain ⟨s,t,_,_,st,sb,td,⟨N⟩,⟨M⟩⟩ := P.nominations dual f slack four
  obtain ⟨F,valid,sat,_,_,tables,_⟩ := P.midpoint_stock dual oe f slack four
  exact P.incompatible_midpoint N M st sb td valid sat tables

end
end Multiflow.DoubleClique.Island.PriceFour.PairedGates
