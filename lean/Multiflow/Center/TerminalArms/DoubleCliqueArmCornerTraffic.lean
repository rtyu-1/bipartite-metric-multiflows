import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerFeasible
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourDestinations

/-! Restoring an exterior minimizer against the actual loads of a saturated
stock gives a star inequality with equality information on original routes. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit Finset
open private weightedLength interchange value_le_weighted tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

def restoredPin (S : SingleArm D s) (U : Row n m) (z : Site n m) : Pinned B.G :=
  D.atSite (minimizingPin D (S.profileOf U)) z

def loadedStar (F : Stock B.G) (U : Row n m) (z : Site n m) : ℝ :=
  ∑ j : FourPorts, (siteDist z (fill s U j) : ℝ) * load F (D.arm j)

/-- Any pin row bounds the true load vector. Equality makes every positive
route geodesic and every exterior edge carrying less than its capacity free
under the restored pin. -/
theorem SingleArm.loaded_star (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (U : Row n m) (z : Site n m) :
    let w := (S.price U : ℝ) + loadedStar (D:=D) (s:=s) F U z
    0 ≤ w ∧ (w = 0 →
      (∀ a ∈ F, 0<a.2 → pathLength (lengthOf (restoredPin S U z).val) a.1 = (dist a.1.src a.1.dst : ℝ)) ∧
      ∀ e, e ∉ D.armSet → load F e < B.c e → lengthOf (restoredPin S U z).val e = 0) := by
  let f := minimizingPin D (S.profileOf U)
  let h := restoredPin S U z
  let l := lengthOf h.val
  let E : Finset (Fin B.G.nE) := univ \ D.armSet
  let ext := ∑ e ∈ E, l e * load F e
  let star := loadedStar (D:=D) (s:=s) F U z
  have lab (i) : f.val (D.neighbor i) = fill s U i := congrFun (minimizing_labels D (S.profileOf U)) i
  have arm (i) : l (D.arm i) = (siteDist z (fill s U i) : ℝ)/2 := by
    change lengthOf (D.atSite f z).val _ = _
    rw [D.atSite_arm,lab]
  have split : weightedLength l F = ext + star/2 := by
    rw [interchange,← sum_sdiff (subset_univ D.armSet)]
    congr 1
    rw [FourFork.armSet,sum_map]
    simp only [Function.Embedding.coeFn_mk,arm,star,loadedStar,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    ring
  have adm := pinned_admissible h.val h.property
  have lower := value_le_weighted adm F valid.1
  have le (e) : l e * load F e ≤ l e * (B.c e : ℝ) := mul_le_mul_of_nonneg_left (valid.2 e) (adm.1 e)
  have upper : ext ≤ D.exteriorScore h := sum_le_sum (fun e _ => le e)
  have price := S.cast_price U
  change (S.price U : ℝ) = 2*D.exteriorScore f - 2*terminalCeiling B.G B.c at price
  have same : D.exteriorScore h = D.exteriorScore f := D.exterior_unchanged f z
  have top := (ceiling_iff_saturated valid).mpr sat
  change 0 ≤ (S.price U : ℝ) + star ∧ (_ → _)
  refine ⟨by linarith only [price,same,top,upper,lower,split],?_⟩
  intro eq
  change (S.price U : ℝ) + star = 0 at eq
  have tight : value F = weightedLength l F := by linarith only [price,same,top,upper,lower,split,eq]
  refine ⟨tight_of_weighted_eq adm F valid.1 tight,?_⟩
  have ex : ext = D.exteriorScore h := by linarith only [price,same,top,tight,split,eq]
  intro e off slack
  have fin := (sum_eq_sum_iff_of_le (s:=E) (fun j _ => le j)).mp ex e (by simp [E,off])
  exact (mul_eq_zero.mp (show l e * ((B.c e : ℝ)-load F e) = 0 by linarith only [fin])).resolve_right
    (sub_ne_zero.mpr (ne_of_gt slack))

open PriceFour.Mixed
open private real_shape equal_on measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private ends_at_four from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill

/-- The physical four-port numbers are zero for the true arm and 1,2,3
for the three entries of an exterior row. -/
def ordinaryPort (i : Fin 3) : Fin 4 := ⟨i.val+1,by omega⟩

private theorem indicators (p : Route B.G) :
    let x := mark (ports D) p
    single x 0 ≤ single x 1 + single x 2 + single x 3 ∧
    (single x 0 = single x 1 + single x 2 + single x 3 →
      ∀ i : Fin 3, x (ordinaryPort i) = true → x 0 = true) := by
  let x := mark (ports D) p
  have hp := real_shape D B.one p
  change shape x at hp
  have hreal (u : Fin 4) : single x u = (if x u then (1:ℕ) else 0) := by
    unfold single
    cases x u <;> norm_num
  have finite : ∀ z : Fin 4 → Bool, shape z →
      (if z 0 then 1 else 0 : ℕ) ≤ (if z 1 then 1 else 0) + (if z 2 then 1 else 0) + (if z 3 then 1 else 0) ∧
      ((if z 0 then 1 else 0 : ℕ) = (if z 1 then 1 else 0) + (if z 2 then 1 else 0) + (if z 3 then 1 else 0) →
        ∀ i : Fin 3, z (ordinaryPort i)=true → z 0=true) := by
    unfold shape
    decide +kernel
  obtain ⟨le,all⟩ := finite x hp
  change single x 0 ≤ single x 1+single x 2+single x 3 ∧
    (single x 0 = single x 1+single x 2+single x 3 → ∀ i : Fin 3, x (ordinaryPort i)=true → x 0=true)
  simp only [hreal]
  exact ⟨by exact_mod_cast le,fun eq => all (by exact_mod_cast eq)⟩

private theorem port_sum (a : Fin 4 → ℝ) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    a 1+a 2+a 3 = a (ordinaryPort i)+a (ordinaryPort j)+a (ordinaryPort k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (dsimp [ordinaryPort,Fin.isValue] <;> ring)

/-- Restoring the center leaves all three prescribed neighbor labels intact. -/
theorem SingleArm.restored_neighbor (S : SingleArm D s) (U : Row n m) (z : Site n m) (l : Fin 3) :
    (restoredPin S U z).val ((ports D).neighbor (ordinaryPort l)) = U l := by
  have keep (m : FourPorts) : (restoredPin S U z).val (D.neighbor m) = fill s U m := by
    have e := congrFun (minimizing_labels D (S.profileOf U)) m
    change (minimizingPin D (S.profileOf U)).val (D.neighbor m) = fill s U m at e
    simpa [restoredPin,FourFork.atSite,D.away] using e
  have e := keep (slot (ordinaryPort l))
  fin_cases l <;> exact e

/-- At its actual root, a sharp split barrier charges only the other two
ordinary ports, at twice the terminal distance of the nominated root. -/
theorem loaded_barrier_star (F : Stock B.G) (s c : Terminal n m) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    loadedStar (D:=D) (s:=s) F (barrierRow s c i) (natural s) =
      2*(dist s c : ℝ)*(load F ((ports D).edge (ordinaryPort j)) + load F ((ports D).edge (ordinaryPort k))) := by
  let U := barrierRow s c i
  let x (l : Fin 4) := if l=0 then (0:ℝ) else
    (siteDist (natural s) (U ⟨l.val-1,by omega⟩) : ℝ) * load F ((ports D).edge l)
  have total : loadedStar (D:=D) (s:=s) F U (natural s) = x 1+x 2+x 3 := by
    simp [loadedStar,x,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,fill,natural_self,
      ports,slot,add_assoc]
    exact add_comm _ _
  have label (l : Fin 3) : x (ordinaryPort l) =
      (if i=l then 0 else (2*(dist s c : ℝ))) * load F ((ports D).edge (ordinaryPort l)) := by
    have h0 : ordinaryPort l ≠ 0 := by fin_cases l <;> decide
    unfold x
    rw [if_neg h0]
    change (siteDist (natural s) (U l) : ℝ) * _ = _
    by_cases e : i=l <;> simp [U,barrierRow,barrier,e,natural_self,natural_distance]
  rw [total,port_sum x i j k ij ik jk,label,label,label,if_pos rfl,if_neg ij,if_neg ik]
  ring

/-- With two half-capacity ordinary ports and the third deleted, both
half units come directly from the true arm. This is pointwise on every
positive original path. -/
theorem SingleArm.two_half_pure (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hi : load F ((ports D).edge (ordinaryPort i)) ≤ 1/2)
    (hj : load F ((ports D).edge (ordinaryPort j)) ≤ 1/2)
    (hk : load F ((ports D).edge (ordinaryPort k)) = 0) :
    load F ((ports D).edge (ordinaryPort i)) = 1/2 ∧ load F ((ports D).edge (ordinaryPort j)) = 1/2 ∧
    ∀ a ∈ F, 0<a.2 → ∀ l : Fin 3, a.1.uses ((ports D).edge (ordinaryPort l)) = true →
      a.1.uses (D.arm (0,false)) = true := by
  let P := ports D
  let one (u : Fin 4) (p : Route B.G) := single (mark P p) u
  have full : load F (P.edge 0) = 1 := by
    have e := D.joined (0,false)
    rw [S.root] at e
    have inc : (B.G.edge (P.edge 0)).1 = B.G.terminal s ∨ (B.G.edge (P.edge 0)).2 = B.G.terminal s := by
      rcases e with e|e <;> simp [P,ports,slot,e]
    exact (incident_full_of_terminalLoad valid s (sat.1 s) _ inc).trans (by rw [B.one]; norm_num)
  have measured (u) : bill F (one u) = load F (P.edge u) := measure_port P F u
  have lower := bill_mono_on F valid.1 (one 0) (fun p => one 1 p + one 2 p + one 3 p)
    (fun a _ _ => (indicators (D:=D) a.1).1)
  rw [bill_add,bill_add,measured,measured,measured,measured,full] at lower
  have perm := port_sum (fun u => load F (P.edge u)) i j k ij ik jk
  dsimp only at perm
  change load F (P.edge (ordinaryPort i)) ≤ _ at hi
  change load F (P.edge (ordinaryPort j)) ≤ _ at hj
  change load F (P.edge (ordinaryPort k)) = _ at hk
  rw [perm,hk,add_zero] at lower
  refine ⟨by linarith,by linarith,?_⟩
  have upper : bill F (fun p => one 1 p + one 2 p + one 3 p) ≤ bill F (one 0) := by
    rw [bill_add,bill_add,measured,measured,measured,measured,full,perm,hk]; linarith
  have eq := equal_on F valid.1 (one 0) (fun p => one 1 p + one 2 p + one 3 p)
    (fun a _ _ => (indicators (D:=D) a.1).1) upper
  intro a ha pos
  exact (indicators (D:=D) a.1).2 (eq a ha pos)

/-- At a two-port corner a sharp same-side nomination of split i fixes
the endpoint pair of all positive paths on the other open port j. -/
theorem SingleArm.corner_root_pair (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hi : load F ((ports D).edge (ordinaryPort i)) ≤ 1/2)
    (hj : load F ((ports D).edge (ordinaryPort j)) ≤ 1/2)
    (hk : load F ((ports D).edge (ordinaryPort k)) = 0) (c : Terminal n m)
    (same : dist s c=2) (sharp : S.price (barrierRow s c i) = -2) :
    load F ((ports D).edge (ordinaryPort j)) = 1/2 ∧
    ∀ a ∈ F, 0<a.2 → a.1.uses ((ports D).edge (ordinaryPort j)) = true →
      a.1.uses (D.arm (0,false)) = true ∧ ((a.1.src=s ∧ a.1.dst=c) ∨ (a.1.src=c ∧ a.1.dst=s)) := by
  obtain ⟨_,jfull,pure⟩ := S.two_half_pure F valid sat i j k ij ik jk hi hj hk
  let U := barrierRow s c i
  let h := restoredPin S U (natural s)
  have head : h.val v = natural s := D.atSite_here ..
  have geom := S.loaded_star F valid sat U (natural s)
  have balanced : (S.price U : ℝ) + loadedStar (D:=D) (s:=s) F U (natural s) = 0 := by
    rw [loaded_barrier_star F s c i j k ij ik jk,same,jfull,hk]
    change ((S.price (barrierRow s c i) : ℤ) : ℝ) + _ = 0
    rw [sharp]; norm_num
  have path := ((geom.2 balanced).1)
  have hfar : h.val ((ports D).neighbor (ordinaryPort j)) = natural c := by
    rw [S.restored_neighbor]; simp [U,barrierRow,barrier,ij]
  let π := Equiv.swap (0 : Fin 4) (ordinaryPort j)
  let P : Ports B.G := ⟨v,fun l => (ports D).edge (π l),fun l => (ports D).neighbor (π l),
    fun l => (ports D).joins (π l)⟩
  have inj : Function.Injective P.edge := (D.arm.injective.comp slot_bijective.1).comp π.injective
  have allEdges (e w) (hit : B.G.Joins e P.center w) : e ∈ Set.range P.edge := by
    obtain ⟨a,ha⟩ := covers_ports D B.one e w hit
    exact ⟨π.symm a,by simpa [P] using ha⟩
  have h0 : P.edge 0 = (ports D).edge (ordinaryPort j) := by simp [P,π]
  have far : h.val (P.neighbor 0) = natural c := by simpa [P,π] using hfar
  have four : SplitMetric.d (natural s) (natural c) = 4 := by simp [SplitMetric.d,natural_distance,same]
  refine ⟨jfull,?_⟩
  intro a ha pos used
  refine ⟨pure a ha pos j used,?_⟩
  rw [← h0] at used
  rcases decompose P allEdges a.1.steps a.1.walksTo a.1.simple (D.ordinary _).symm (D.ordinary _).symm with off|⟨l,r,_,⟨T⟩⟩
  · exact (off _ (List.contains_iff_mem.mp used) ⟨0,rfl⟩).elim
  · have ends := ends_at_four P h a.1 T (path a ha pos) (natural s) (natural c) head far four
    rcases (use_iff inj a.1 T 0).mp used with e|e
    · obtain ⟨src,dst⟩ := ends.1 e.symm
      exact Or.inr ⟨PriceFour.roots_equal src,PriceFour.roots_equal dst⟩
    · obtain ⟨dst,src⟩ := ends.2 e.symm
      exact Or.inl ⟨PriceFour.roots_equal src,PriceFour.roots_equal dst⟩

/-- With both retained ports nominating the same root, one saturated stock
has a pure half of the prescribed terminal pair on each retained port. -/
theorem SingleArm.two_corner_root_pairs (S : SingleArm D s) (dual : PinnedDuality B.G)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (c : Terminal n m)
    (same : dist s c=2) (sharp_i : S.price (barrierRow s c i) = -2)
    (sharp_j : S.price (barrierRow s c j) = -2)
    (rows : ∀ (U : Row n m) (z : Site n m), 0 ≤ 2*S.price U +
      (2*(siteDist z (natural s) : ℤ) + ∑ l, if l=k then 0 else (siteDist z (U l) : ℤ))) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F (D.arm (port k)) = 0 ∧ ∀ l : Fin 3, l=i ∨ l=j →
      load F (D.arm (port l)) = 1/2 ∧
      ∀ a ∈ F, 0<a.2 → a.1.uses (D.arm (port l)) = true →
        a.1.uses (D.arm (0,false)) = true ∧
          ((a.1.src=s ∧ a.1.dst=c) ∨ (a.1.src=c ∧ a.1.dst=s)) := by
  obtain ⟨F,valid,sat,cap⟩ := S.half_corner_stock dual (fun l => decide (l≠k))
    (fun U z => by simpa [ite_not] using rows U z)
  have edge (l) : (ports D).edge (ordinaryPort l) = D.arm (port l) := by fin_cases l <;> rfl
  have empty : load F (D.arm (port k)) = 0 := by
    apply le_antisymm (by simpa using cap k)
    unfold load
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    split <;> first | exact valid.1 a ha | exact le_rfl
  have hi : load F ((ports D).edge (ordinaryPort i)) ≤ 1/2 := by simpa [edge,ik] using cap i
  have hj : load F ((ports D).edge (ordinaryPort j)) ≤ 1/2 := by simpa [edge,jk] using cap j
  have hk : load F ((ports D).edge (ordinaryPort k)) = 0 := (edge k) ▸ empty
  have first := S.corner_root_pair F valid sat j i k ij.symm jk ik hj hi hk c same sharp_j
  have second := S.corner_root_pair F valid sat i j k ij ik jk hi hj hk c same sharp_i
  simp only [edge] at first second
  refine ⟨F,valid,sat,empty,?_⟩
  rintro l (rfl|rfl) <;> assumption

end
end Multiflow.DoubleClique.Island.ExteriorPrice
