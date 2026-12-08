import Multiflow.Center.NeighborLabels.DoubleCliqueABBActiveExact

/-! The active barrier is geodesic on all source-bank paths of an ABB
corner. The only positive ordinary transit has both ends on the other bank. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit Rooted SplitMetric PriceFour.Mixed
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private route_sum from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourSlices
open private edge_on from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private edge from Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTraffic
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

theorem SingleArm.active_pure_arm_geodesic (S : SingleArm D s) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (i : Fin 3) (c : Terminal n m)
    (sc : dist s c=2) (sharp : S.price (barrierRow s c i) = -2)
    (half : load F ((ports D).edge (ordinaryPort i))=1/2)
    (pure : ∀ a∈F, 0<a.2 → a.1.uses ((ports D).edge (ordinaryPort i))=true →
      a.1.uses ((ports D).edge 0)=true) (a : Route B.G × ℝ) (ha : a∈F) (pos : 0<a.2)
    (on : a.1.uses ((ports D).edge 0)=true) :
    pathLength (lengthOf (restoredPin S (barrierRow s c i) (natural s)).val) a.1=dist a.1.src a.1.dst := by
  let P := ports D
  let U := barrierRow s c i
  let f := minimizingPin D (S.profileOf U)
  let g := restoredPin S U (natural s)
  let p := a.1
  have offLeg (xs : PhysicalSteps B.G) (out : Outside P xs) :
      pathSum (toll P f.val) xs = pathSum (edgeMetric g) xs := by
    unfold pathSum
    congr 1
    apply List.map_congr_left
    intro e he
    have off := out e he
    have away : ¬ ((B.G.edge e).1=v ∨ (B.G.edge e).2=v) :=
      fun inc => by
        obtain ⟨j,rfl⟩ := D.cover e (by rw [B.one]; decide) inc
        exact off ((range_ports D _).mpr (D.mem_armSet _))
    rw [not_or] at away
    simp [toll,off,edgeMetric,g,f,restoredPin,FourFork.atSite,away.1,away.2]
  have scaled (p : Route B.G) : pathSum (edgeMetric g) p.steps=2*pathLength (lengthOf g.val) p := by
    rw [pathLength_eq_steps]
    unfold pathSum
    rw [List.map_map]
    have mul (xs : PhysicalSteps B.G) : (xs.map (edgeMetric g ∘ Prod.fst)).sum =
        2*(xs.map fun z => lengthOf g.val z.1).sum := by
      induction xs with
      | nil => simp
      | cons z xs ih => simp [ih,edgeMetric,d,lengthOf]; ring
    exact mul _
  have tags (k : Fin 4) : fill s U (slot k)=if k=0 ∨ k=ordinaryPort i then natural s else natural c := by
    fin_cases i <;> fin_cases k <;> rfl
  have charge (k) : edgeMetric g (P.edge k) = if k=0 ∨ k=ordinaryPort i then 0 else 4 := by
    rw [edge_on]
    have z : g.val P.center=natural s := D.atSite_here ..
    have neighbor : g.val (P.neighbor k)=fill s U (slot k) := by
      have e := congrFun (minimizing_labels D (S.profileOf U)) (slot k)
      change f.val (D.neighbor (slot k))=fill s U (slot k) at e
      simpa only [g,P,ports,restoredPin,FourFork.atSite,D.away,if_false] using e
    rw [z,neighbor,tags]
    split_ifs <;> simp [d,natural_self,natural_distance,sc]
  rcases decompose P (covers_ports D B.one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm
      with out|⟨l,r,lr,⟨T⟩⟩
  · exact (out _ (List.contains_iff_mem.mp on) ⟨0,rfl⟩).elim
  have used (q) : p.uses (P.edge q)=true ↔ q=l ∨ q=r := use_iff (D.arm.injective.comp slot_bijective.1) p T q
  have arm := (used 0).mp on
  have flag : (if p.uses (P.edge (ordinaryPort i)) then (1:ℝ) else 0) =
      if ordinaryPort i=l ∨ ordinaryPort i=r then 1 else 0 := by simp only [used]
  have account := (S.active_pure_account F valid sat i c sharp half pure).2.1 a ha pos
  change 2*(dist p.src p.dst : ℝ)-pathSum (toll P f.val) p.steps =
    (if p.uses (P.edge 0) then (1:ℝ) else 0)*4 +
    (if p.uses (P.edge (ordinaryPort i)) then (1:ℝ) else 0)*(-4) at account
  change p.uses (P.edge 0)=true at on
  have zero (k) : toll P f.val (P.edge k)=0 := if_pos ⟨k,rfl⟩
  rw [if_pos on,flag,route_sum p T,offLeg _ T.leftOutside,offLeg _ T.rightOutside,zero,zero] at account
  have total := scaled p
  rw [route_sum p T,charge,charge] at total
  have balance : (if l=0 ∨ l=ordinaryPort i then (0:ℝ) else 4) +
      (if r=0 ∨ r=ordinaryPort i then (0:ℝ) else 4) =
      4+(if ordinaryPort i=l ∨ ordinaryPort i=r then (1:ℝ) else 0)*(-4) := by
    have tab : ∀ (i : Fin 3) (l r : Fin 4), l≠r → (0=l ∨ 0=r) →
        (if l=0 ∨ l=ordinaryPort i then (0:ℕ) else 4)+(if r=0 ∨ r=ordinaryPort i then 0 else 4) =
          if ordinaryPort i=l ∨ ordinaryPort i=r then 0 else 4 := by decide +kernel
    have row := congrArg (Nat.cast (R:=ℝ)) (tab i l r lr arm)
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat] at row
    rw [row]
    split_ifs <;> norm_num
  change pathLength (lengthOf g.val) p=_
  linarith only [account,total,balance]

/-- A source-bank path of an ABB half corner is geodesic for the active
pin, even if it visits the source fork. -/
theorem SingleArm.abb_source_bank_geodesic (S : SingleArm D s) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ l, load F (D.arm (port l))≤1/2) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (c b d : Terminal n m) (sc : dist s c=2) (sb : dist s b=1) (sd : dist s d=1)
    (ci : S.price (barrierRow s c i) = -2) (bj : S.price (barrierRow s b j) = -2)
    (dk : S.price (barrierRow s d k) = -2) (a : Route B.G × ℝ) (ha : a∈F) (pos : 0<a.2)
    (bank : terminalBlue a.1.src=terminalBlue s) :
    pathLength (lengthOf (restoredPin S (barrierRow s c i) (natural s)).val) a.1=dist a.1.src a.1.dst := by
  obtain ⟨fills,turns⟩ := S.abb_positive_turns F valid sat caps i j k ij ik jk b d sb sd bj dk
  have half : load F ((ports D).edge (ordinaryPort i))=1/2 := (edge i) ▸ fills i
  have pure (z) (hz : z∈F) (p : 0<z.2) (h : z.1.uses ((ports D).edge (ordinaryPort i))=true) :
      z.1.uses ((ports D).edge 0)=true := (turns z hz p).1 (edge i ▸ h)
  rcases decompose (ports D) (covers_ports D B.one) a.1.steps a.1.walksTo a.1.simple
    (D.ordinary _).symm (D.ordinary _).symm with off|⟨l,r,lr,⟨T⟩⟩
  · exact (S.active_pure_exact F valid sat i c ci half pure).2 a ha pos off
  apply S.active_pure_arm_geodesic F valid sat i c sc ci half pure a ha pos
  have used (q) : a.1.uses ((ports D).edge q)=true ↔ q=l ∨ q=r := use_iff (D.arm.injective.comp slot_bijective.1) a.1 T q
  have classes := (by decide +kernel : ∀ (i j k : Fin 3) (l r : Fin 4), i≠j → i≠k → j≠k → l≠r →
    (0=l ∨ 0=r) ∨ (ordinaryPort i=l ∨ ordinaryPort i=r) ∨
    (l=ordinaryPort j ∧ r=ordinaryPort k) ∨ (l=ordinaryPort k ∧ r=ordinaryPort j)) i j k l r ij ik jk lr
  have other (q : Terminal n m) (opp : dist s q=1) : a.1.src≠q := by
    rintro eq
    rw [eq] at bank
    cases s <;> cases q <;> simp_all [terminalBlue,dist] <;> split_ifs at * <;> simp_all
  rcases classes with arm|active|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (used 0).mpr arm
  · exact pure a ha pos ((used _).mpr active)
  · exact (other d sd ((turns a ha pos).2.1 T).1).elim
  · exact (other b sb ((turns a ha pos).2.2 T).1).elim

end
end Karzanov.DoubleClique.Island.ExteriorPrice
