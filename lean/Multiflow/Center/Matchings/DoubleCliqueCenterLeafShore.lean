import Multiflow.Center.Matchings.DoubleCliqueCenterLeafMetric
import Multiflow.Center.Configuration.DoubleCliqueCenterDualUnique
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafPins
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor

/-! All true arms off a three-arm leaf have the opposite color,
including those arbitrarily far from the leaf in the ordinary graph. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open LeafMetric
open private distance_class from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor
variable {n m : ℕ} {G : Network n m}

private theorem exterior_price {r s t u : Terminal n m}
    (st : dist s t=2) (su : dist s u=2) (tu : dist t u=2) (col : terminalBlue r=terminalBlue s) :
    4 ≤ dist s r + dist t r + dist u r := by
  have a := (distance_class s t).mp st
  have b := (distance_class s u).mp su
  have c := (distance_class t u).mp tu
  have first (ne : s ≠ r) := (distance_class s r).mpr ⟨ne,col.symm⟩
  have second (ne : t ≠ r) := (distance_class t r).mpr ⟨ne,a.2.symm.trans col.symm⟩
  have third (ne : u ≠ r) := (distance_class u r).mpr ⟨ne,b.2.symm.trans col.symm⟩
  by_cases h : s=r
  · subst r
    have := second a.1.symm
    have := third b.1.symm
    omega
  by_cases k : t=r
  · subst r
    have := first a.1
    have := third c.1.symm
    omega
  have := first h
  have := second k
  omega

private theorem along {f : Fin G.nV → Site n m} (xs : PhysicalSteps G) {s t}
    (walk : G.WalksTo s xs t)
    (flat : ∀ e ∈ xs.map Prod.fst, f (G.edge e).1 = f (G.edge e).2) : f s=f t := by
  induction xs generalizing s with
  | nil => exact congrArg f walk
  | cons z xs ih =>
    have eq := flat z.1 (by simp)
    have tail := ih walk.2 (fun e he => flat e (List.mem_cons_of_mem _ he))
    rcases walk.1 with h|h
    · exact (by simpa only [h] using eq : f s=f z.2).trans tail
    · exact (by simpa only [h] using eq.symm : f s=f z.2).trans tail

/-- Every true terminal arm attached to any ordinary site other than the
leaf belongs to the opposite color. The graph may contain parallel edges. -/
theorem CenterCase.pendant_exterior_color (B : CenterCase n m centerOrigin)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true)))
    (x : Fin B.G.nV) (ordinary : CutParity.Ordinary B.G x) (different : x ≠ v)
    (j : Fin B.G.nE) (r : Terminal n m) (jr : B.G.Joins j x (B.G.terminal r)) :
    terminalBlue r ≠ terminalBlue s := by
  classical
  let i : FourPorts := (1,true)
  let e := D.arm i
  let w := D.neighbor i
  obtain ⟨F,cut,sat,pins⟩ := B.pendant_center_pins D dual s t u hs ht hu ord
  obtain ⟨f,fc,fs,fq⟩ := pins s (Or.inl rfl)
  obtain ⟨g,gc,gt,gq⟩ := pins t (Or.inr (Or.inl rfl))
  obtain ⟨h,hc,hu',hq⟩ := pins u (Or.inr (Or.inr rfl))
  have pair {p q : FourPorts} {y z : Terminal n m} (ne : p ≠ q)
      (a : D.neighbor p = B.G.terminal y) (b : D.neighbor q = B.G.terminal z) : dist y z=2 :=
    B.distinct_same_color_arms dual D.ordinary (D.arm p) (D.arm q) (fun eq => ne (D.arm.injective eq))
      y z (a ▸ D.joined p) (b ▸ D.joined q)
  have st := pair (p := (0,false)) (q := (0,true)) (by decide) hs ht
  have su := pair (p := (0,false)) (q := (1,false)) (by decide) hs hu
  have tu := pair (p := (0,true)) (q := (1,false)) (by decide) ht hu
  have valid : Feasible B.G B.c F := by
    refine ⟨cut.1,fun k => (cut.2 k).trans ?_⟩
    by_cases eq : k=D.arm (1,true) <;> simp [eq]
  have top := (ceiling_iff_saturated valid).mpr sat
  have certificate := admissible (D.joined i) st su tu f g h fc gc hc fs gt hu'
  have eq : dualCost B.G B.c (mean e f g h) = terminalCeiling B.G B.c := by
    have price := mean_cost B.c e f g h
    rw [skip_cost,skip_cost,skip_cost] at price
    change pinnedCost (fun k => if k=e then 0 else B.c k) f = value F at fq
    change pinnedCost (fun k => if k=e then 0 else B.c k) g = value F at gq
    change pinnedCost (fun k => if k=e then 0 else B.c k) h = value F at hq
    linarith
  have unique := B.dual_unique (dual _) _ certificate eq
  have scattered (k) (nk : k ≠ e) (ok : IsOrdinaryEdge B.G k) :
      lengthOf f.val k = 0 ∧ lengthOf g.val k = 0 ∧ lengthOf h.val k = 0 := by
    have H := congrFun unique k
    change (skip e f k + skip e g k + skip e h k)/3 = _ at H
    simp only [skip,if_neg nk] at H
    have zero : lengthOf (SaturatedCenter.pin B.G).val k = 0 := by
      simp [lengthOf,SaturatedCenter.pin_ordinary ok.1,SaturatedCenter.pin_ordinary ok.2,siteDist]
    rw [zero] at H
    have F0 := (pinned_admissible f.val f.property).1 k
    have G0 := (pinned_admissible g.val g.property).1 k
    have H0 := (pinned_admissible h.val h.property).1 k
    exact ⟨by linarith,by linarith,by linarith⟩
  have avoid (k) (nk : k ≠ e) (ok : IsOrdinaryEdge B.G k) :
      (B.G.edge k).1 ≠ v ∧ (B.G.edge k).2 ≠ v := by
    apply not_or.mp
    intro atv
    obtain ⟨⟨a,b⟩,rfl⟩ := D.cover k (by rw [B.one]; decide) atv
    have away : CutParity.Ordinary B.G (D.neighbor (a,b)) := by
      rcases D.joined (a,b) with d|d
      · simpa only [d,Prod.snd] using ok.2
      · simpa only [d,Prod.fst] using ok.1
    fin_cases a <;> cases b
    · exact away _ hs
    · exact away _ ht
    · exact away _ hu
    · exact nk rfl
  have propagate (p : Pinned B.G) (z : Terminal n m) (pw : p.val w = natural z)
      (flat : ∀ k, k ≠ e → IsOrdinaryEdge B.G k → lengthOf p.val k=0) : p.val x=natural z := by
    let label (a : Fin B.G.nV) := if a=v then natural z else p.val a
    have same (k) (ok : IsOrdinaryEdge B.G k) : label (B.G.edge k).1 = label (B.G.edge k).2 := by
      by_cases nk : k=e
      · subst k
        rcases D.joined i with d|d <;> simp [e,label,d,D.away,show p.val (D.neighbor i)=natural z from pw]
      · have ab := avoid k nk ok
        simp only [label,if_neg ab.1,if_neg ab.2]
        apply (siteDist_eq_zero _ _).mp
        have H := flat k nk ok
        unfold lengthOf at H
        exact_mod_cast (show (siteDist (p.val (B.G.edge k).1) (p.val (B.G.edge k).2) : ℝ)=0 by linarith)
    obtain ⟨xs,walk,live⟩ := B.conn v x D.ordinary ordinary
    have chain := along (f := label) xs walk (fun k hk => same k (live k hk).2)
    simpa [label,different] using chain.symm
  have fx := propagate f s fs (fun k nk ok => (scattered k nk ok).1)
  have gx := propagate g t gt (fun k nk ok => (scattered k nk ok).2.1)
  have hx := propagate h u hu' (fun k nk ok => (scattered k nk ok).2.2)
  have je : j ≠ e := by
    intro hit
    subst j
    have ok : IsOrdinaryEdge B.G e := by
      rcases D.joined i with d|d <;> simp only [e,IsOrdinaryEdge,d,Prod.fst,Prod.snd]
      · exact ⟨D.ordinary,ord⟩
      · exact ⟨ord,D.ordinary⟩
    rcases jr with d|d
    · exact ok.2 _ (congrArg Prod.snd d)
    · exact ok.1 _ (congrArg Prod.fst d)
  have H := congrFun unique j
  change (skip e f j + skip e g j + skip e h j)/3 = _ at H
  simp only [skip,if_neg je,arm_price jr,fx,gx,hx,f.property,g.property,h.property,
    SaturatedCenter.pin_ordinary ordinary,(SaturatedCenter.pin B.G).property,natural_distance] at H
  have center : siteDist .center (natural r) = 2 := by cases r <;> rfl
  rw [center] at H
  push_cast at H
  intro color
  have large : (4:ℝ) ≤ (dist s r : ℝ) + dist t r + dist u r := by exact_mod_cast exterior_price st su tu color
  linarith

end
end Multiflow.DoubleClique.Island
