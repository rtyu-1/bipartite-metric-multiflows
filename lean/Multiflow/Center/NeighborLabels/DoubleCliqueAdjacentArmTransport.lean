import Multiflow.Center.TerminalArms.DoubleCliqueArmDeficit

/-! Transport an exact exterior witness across one physical ordinary
edge. Repricing the neighboring center keeps the two exterior functions
on the same original graph; the shared edge cancels from the bill. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm
open private filled port_inj from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate

variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}

def neighborRow (i : Fin 3) (z x : Site n m) : Row n m := fun j => if i=j then z else x

private theorem star_neighbor (s : Terminal n m) (i : Fin 3) (z x y : Site n m) :
    star (fill s (neighborRow i z x)) y =
      siteDist y (natural s) + siteDist y z + 2*siteDist y x := by
  fin_cases i <;> simp [star,fill,neighborRow,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega

private theorem original_star (g : Pinned B.G) :
    (star (labels D g) (g.val v) : ℝ) = 2*D.starScore g := by
  unfold star FourFork.starScore
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.length_arm]
  unfold labels
  ring

private theorem price_le_at_pin (S : SingleArm D s) (U : Row n m) (g : Pinned B.G)
    (h : labels D g = fill s U) :
    (S.price U : ℝ) + (star (fill s U) (g.val v) : ℝ) ≤
      2*(pinnedCost B.c g - terminalCeiling B.G B.c) := by
  have same : S.profileOf U = profile D g := Subtype.ext h.symm
  have lower := cost_le D g
  rw [← same,← S.cast_price] at lower
  rw [← h,original_star,D.oldPrice_eq]
  linarith

private theorem label_at (S : SingleArm D s) (U : Row n m) (g : Pinned B.G)
    (ordinary : ∀ j, g.val (D.neighbor (port j)) = U j) : labels D g = fill s U := by
  funext p
  obtain ⟨k,b⟩ := p
  fin_cases k <;> cases b
  · exact (congrArg g.val S.root).trans (g.property s)
  · exact ordinary 0
  · exact ordinary 1
  · exact ordinary 2

/-- Transport an arbitrary tight exterior row. The two near nonshared
edges have slack and consequently both receive the label at the near
end of the shared edge. The star terms include the shared edge on both
sides of the inequality. -/
theorem SingleArm.transport_exact_row (S : SingleArm D s) (T : SingleArm E t)
    (i k : Fin 3) (across : D.neighbor (port i)=w) (back : E.neighbor (port k)=v)
    (V : Row n m) (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (tight : T.deficit F V = -(T.price V : ℝ))
    (spare : ∀ h, h≠i → load F (D.arm (port h)) < B.c (D.arm (port h))) (z : Site n m) :
    S.price (neighborRow i z (V k)) + (star (fill s (neighborRow i z (V k))) (V k) : ℤ) ≤
      T.price V + (star (fill t V) z : ℤ) := by
  let p := minimizingPin E (T.profileOf V)
  have pin (h : Fin 3) : p.val (E.neighbor (port h)) = V h := by
    have l := congrFun (minimizing_labels E (T.profileOf V)) (port h)
    change p.val (E.neighbor (port h)) = fill t V (port h) at l
    simpa only [filled] using l
  have own : p.val v = V k := by simpa only [back] using pin k
  have vw : v≠w := back ▸ E.away (port k)
  have flat := (T.deficit_bound F V feas sat).2.mp tight
  have other (h : Fin 3) (hi : h≠i) : D.neighbor (port h) ≠ w := by
    rw [← across]
    exact S.injective.ne (port_inj.ne hi)
  have collapse (h : Fin 3) (hi : h≠i) : p.val (D.neighbor (port h)) = V k := by
    have outside : D.arm (port h) ∉ E.armSet := by
      intro mem
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp mem
      have incident := E.joined a
      change E.arm a = D.arm (port h) at ha
      rw [ha] at incident
      rcases incident with eq|eq <;> rcases D.joined (port h) with edge|edge <;>
        rw [edge] at eq <;> obtain ⟨left,right⟩ := Prod.mk.inj eq <;>
        first | exact vw left | exact vw right | exact other h hi left | exact other h hi right
    have zero := flat _ outside (spare h hi)
    rw [D.length_arm] at zero
    change (siteDist (p.val v) (p.val (D.neighbor (port h))) : ℝ)/2=0 at zero
    rw [own] at zero
    exact ((siteDist_eq_zero _ _).mp (by exact_mod_cast (show (siteDist (V k) (p.val (D.neighbor (port h))) : ℝ)=0 by linarith))).symm
  let g := E.atSite p z
  have gv : g.val v = V k := by simp [g,FourFork.atSite,vw,own]
  have lab : labels D g = fill s (neighborRow i z (V k)) := by
    apply label_at S
    intro h
    by_cases hi : h=i
    · subst h; simp [g,neighborRow,across]
    · simp [g,FourFork.atSite,neighborRow,Ne.symm hi,other h hi,collapse h hi]
  have recv := price_le_at_pin S _ g lab
  rw [gv] at recv
  have send := extension_price E (T.profileOf V) z
  change cost E (T.profileOf V) + (star (fill t V) z : ℝ) =
    2*(pinnedCost B.c g - terminalCeiling B.G B.c) at send
  rw [← T.cast_price] at send
  exact_mod_cast (show (S.price (neighborRow i z (V k)) : ℝ) + (star (fill s (neighborRow i z (V k))) (V k) : ℝ) ≤
    (T.price V : ℝ) + (star (fill t V) z : ℝ) by linarith only [recv,send])

/-- For an exact witness at the far star, equality on a saturated stock
collapses both slack nonshared ordinary edges at the near star. Reinserting
the far center at any label then bounds the actual near exterior row. -/
theorem SingleArm.neighbor_transport (S : SingleArm D s) (T : SingleArm E t)
    (i k j : Fin 3) (jk : j≠k) (across : D.neighbor (port i)=w)
    (back : E.neighbor (port k)=v) (x : Site n m)
    (sharp : T.price (barrier t x j) = -2)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (tight : T.deficit F (barrier t x j) = 2)
    (spare : ∀ h, h ≠ i → load F (D.arm (port h)) < B.c (D.arm (port h))) (z : Site n m) :
    S.price (neighborRow i z x) ≤ -2 - (siteDist (natural s) x : ℤ) +
      2*(siteDist (natural t) z : ℤ) + (siteDist x z : ℤ) := by
  have eq : T.deficit F (barrier t x j) = -(T.price (barrier t x j) : ℝ) := by rw [sharp,tight]; norm_num
  have paid := S.transport_exact_row T i k across back _ F feas sat eq spare z
  change S.price (neighborRow i z _) + _ ≤ T.price (barrier t x j) + (star (fill t (neighborRow j (natural t) x)) z : ℤ) at paid
  have atK : barrier t x j k = x := if_neg jk
  rw [atK,sharp,star_neighbor,star_neighbor,siteDist_symm x (natural s),siteDist_symm z (natural t),siteDist_symm z x] at paid
  have xx := (siteDist_eq_zero x x).mpr rfl
  rw [xx] at paid
  push_cast at paid
  omega

/-- Transport when the selected far port is the shared edge itself. -/
theorem SingleArm.shared_neighbor_transport (S : SingleArm D s) (T : SingleArm E t)
    (i k : Fin 3) (across : D.neighbor (port i)=w)
    (back : E.neighbor (port k)=v) (x : Site n m)
    (sharp : T.price (barrier t x k) = -2)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (tight : T.deficit F (barrier t x k) = 2)
    (spare : ∀ h, h ≠ i → load F (D.arm (port h)) < B.c (D.arm (port h))) (z : Site n m) :
    S.price (neighborRow i z (natural t)) ≤ -2 - (siteDist (natural s) (natural t) : ℤ) +
      (siteDist (natural t) z : ℤ) + 2*(siteDist x z : ℤ) := by
  have eq : T.deficit F (barrier t x k) = -(T.price (barrier t x k) : ℝ) := by rw [sharp,tight]; norm_num
  have paid := S.transport_exact_row T i k across back _ F feas sat eq spare z
  change S.price (neighborRow i z _) + _ ≤ T.price (barrier t x k) + (star (fill t (neighborRow k (natural t) x)) z : ℤ) at paid
  have atK : barrier t x k k = natural t := if_pos rfl
  rw [atK,sharp,star_neighbor,star_neighbor,siteDist_symm (natural t) (natural s),
    siteDist_symm z (natural t),siteDist_symm z x,natural_self] at paid
  push_cast at paid
  omega

open private chord_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord

/-- At the natural root of an opposite-color neighbor, the transported
row has chord length two. The split gap then prevents its common label
from being farther from the near root than from the far one. -/
theorem SingleArm.transported_distance (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i : Fin 3) (t : Terminal n m)
    (cross : dist s t=1) (x : Site n m)
    (upper : S.price (neighborRow i (natural t) x) ≤ -2 - (siteDist (natural s) x : ℤ) +
      (siteDist x (natural t) : ℤ)) : siteDist (natural s) x ≤ siteDist x (natural t) := by
  let U := neighborRow i (natural t) x
  have i1 : i ≠ i+1 := by fin_cases i <;> decide
  have i2 : i ≠ i+2 := by fin_cases i <;> decide
  have d : siteDist (natural s) (natural t)=2 := by rw [natural_distance,cross]
  have chord : chords (pairing i) (fill s U) = 2 := by
    simp [chord_cyclic,U,neighborRow,i1,i2,d,(siteDist_eq_zero x x).mpr rfl]
  rcases S.split_cost_gap hn hm dual U i with ⟨_,y,canonical⟩ | nonneg
  · have eq : natural t = natural s := by simpa [U,neighborRow,barrier] using congrFun canonical i
    rw [eq,natural_self] at d
    contradiction
  · rw [chord] at nonneg
    change S.price U ≤ _ at upper
    omega

private theorem near_root {s t a : Terminal n m} (cross : dist s t=1) (opp : dist t a=1)
    (bound : 2*dist s a ≤ 2) : a=s := by
  cases s <;> cases t <;> cases a <;> simp only [dist] at cross opp bound <;>
    split_ifs at * <;> simp_all

/-- For opposite-colored actual arms, a far-side tight witness that
nominates the near bank must name the actual near terminal. -/
theorem SingleArm.exact_neighbor_nomination (S : SingleArm D s) (T : SingleArm E t)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i k j : Fin 3) (jk : j≠k) (across : D.neighbor (port i)=w)
    (back : E.neighbor (port k)=v) (a : Terminal n m) (cross : dist s t=1) (opp : dist t a=1)
    (sharp : T.price (barrierRow t a j) = -2) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (tight : T.deficit F (barrierRow t a j) = 2)
    (spare : ∀ h, h ≠ i → load F (D.arm (port h)) < B.c (D.arm (port h))) : a=s := by
  have h := S.neighbor_transport T i k j jk across back (natural a) sharp F feas sat tight spare (natural t)
  rw [natural_self] at h
  have d := S.transported_distance hn hm dual i t cross (natural a) (by simpa using h)
  rw [natural_distance,siteDist_symm,natural_distance,opp] at d
  exact near_root cross opp d

/-- If the far star has two opposite-bank nominations on its nonshared
ports, their two deficits on the same stock must sum to strictly more than
four. In particular this applies to an ABB receiver at its active port. -/
theorem SingleArm.opposite_neighbor_deficit_gt_four (S : SingleArm D s) (T : SingleArm E t)
    (W : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i k j l : Fin 3)
    (jk : j≠k) (lk : l≠k) (jl : j≠l) (across : D.neighbor (port i)=w)
    (back : E.neighbor (port k)=v) (cross : dist s t=1)
    (oj : dist t (W.root j)=1) (ol : dist t (W.root l)=1)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (spare : ∀ h, h≠i → load F (D.arm (port h)) < B.c (D.arm (port h))) :
    4 < T.deficit F (barrierRow t (W.root j) j) + T.deficit F (barrierRow t (W.root l) l) := by
  have low (h) : 2 ≤ T.deficit F (barrierRow t (W.root h) h) := by
    have b := (T.deficit_bound F (barrierRow t (W.root h) h) feas sat).1
    rw [W.price h] at b
    simpa using b
  by_contra! bound
  have dj : T.deficit F (barrierRow t (W.root j) j)=2 := by linarith only [low j, low l,bound]
  have dl : T.deficit F (barrierRow t (W.root l) l)=2 := by linarith only [low j, low l,bound]
  have rj := S.exact_neighbor_nomination T hn hm dual i k j jk across back _ cross oj
    (W.price j) F feas sat dj spare
  have rl := S.exact_neighbor_nomination T hn hm dual i k l lk across back _ cross ol
    (W.price l) F feas sat dl spare
  exact W.table.distinct_opposite j l jl oj rfl (by rw [rj,rl])

end Karzanov.DoubleClique.Island.ExteriorPrice
