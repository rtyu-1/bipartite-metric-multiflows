import Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTraffic
import Multiflow.Center.TerminalArms.DoubleCliqueArmDeficitTurns

/-! The sharp barrier at a pure half port attains its exterior bound on
the same stock. Every positive bypass is geodesic after restoring the
center, including bypasses that use an adjacent star's true arm. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric PriceFour.Mixed
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

/-- On a physical bypass, exterior length equals twice the ordinary path
length for every restoration of the center. -/
private theorem outside_restored (S : SingleArm D s) (U : Row n m) (z : Site n m) (p : Route B.G)
    (off : Outside (ports D) p.steps) :
    exteriorLength (ports D) (minimizingPin D (S.profileOf U)).val p =
      2 * pathLength (lengthOf (restoredPin S U z).val) p := by
  let f := minimizingPin D (S.profileOf U)
  have edge (e : Fin B.G.nE) (he : e ∈ p.steps.map Prod.fst) :
      toll (ports D) f.val e = 2 * lengthOf (restoredPin S U z).val e := by
    have outside := off e he
    have away : ¬ ((B.G.edge e).1 = v ∨ (B.G.edge e).2 = v) := by
      intro inc
      obtain ⟨l,rfl⟩ := D.cover e (by rw [B.one]; decide) inc
      exact outside ((range_ports D _).mpr (D.mem_armSet l))
    rw [not_or] at away
    simp [toll,outside,restoredPin,FourFork.atSite,lengthOf,away.1,away.2,d,f]
    ring
  rw [pathLength_eq_steps]
  unfold exteriorLength
  rw [List.map_map]
  have scale (L : List ℝ) : (L.map (2 * ·)).sum = 2 * L.sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih,mul_add]
  rw [←scale,List.map_map]
  congr 1
  exact List.map_congr_left (fun x hx => edge x.1 (List.mem_map_of_mem hx))

/-- The sharp barrier attains its signed charge on every positive original
path. A bypass is geodesic after restoring the center. -/
theorem SingleArm.active_pure_account (S : SingleArm D s) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (i : Fin 3) (c : Terminal n m)
    (sharp : S.price (barrierRow s c i) = -2)
    (half : load F ((ports D).edge (ordinaryPort i))=1/2)
    (pure : ∀ a∈F, 0<a.2 → a.1.uses ((ports D).edge (ordinaryPort i))=true →
      a.1.uses ((ports D).edge 0)=true) :
    S.deficit F (barrierRow s c i)=2 ∧ (∀ a∈F, 0<a.2 → S.routeDeficit (barrierRow s c i) a.1 =
      (if a.1.uses ((ports D).edge 0) then (1:ℝ) else 0)*4 +
      (if a.1.uses ((ports D).edge (ordinaryPort i)) then (1:ℝ) else 0)*(-4)) ∧
    ∀ a∈F, 0<a.2 → Outside (ports D) a.1.steps →
      pathLength (lengthOf (restoredPin S (barrierRow s c i) (natural s)).val) a.1 =
        (dist a.1.src a.1.dst : ℝ) := by
  let U := barrierRow s c i
  let P := ports D
  let hit (p : Route B.G) (k : Fin 4) : ℝ := if p.uses (P.edge k) then 1 else 0
  let pay (p : Route B.G) := hit p 0 * 4 + hit p (ordinaryPort i) * (-4)
  have unpaid (p : Route B.G) (off : Outside P p.steps) : pay p=0 := by
    have no (k : Fin 4) : p.uses (P.edge k)=false :=
      Bool.eq_false_iff.mpr (fun h => off _ (List.contains_iff_mem.mp h) ⟨k,rfl⟩)
    simp [pay,hit,no]
  have tag (k : Fin 4) : fill s U (slot k) = if k=0 ∨ k=ordinaryPort i then natural s else natural c := by
    fin_cases i <;> fin_cases k <;> rfl
  have bound := S.deficit_turn_bound F U valid.1 pay (fun a _ _ off => (unpaid a.1 off).ge) (by
    intro a ha pos l r lr T
    have used (k) : a.1.uses (P.edge k)=true ↔ k=l ∨ k=r :=
      use_iff (D.arm.injective.comp slot_bijective.1) a.1 T k
    have flag (k) : hit a.1 k = if k=l ∨ k=r then 1 else 0 := by
      by_cases h : k=l ∨ k=r
      · simp [hit,h,(used k).mpr h]
      · simp [hit,h,Bool.eq_false_iff.mpr (fun u => h ((used k).mp u))]
    have purity : ordinaryPort i=l ∨ ordinaryPort i=r → 0=l ∨ 0=r :=
      fun h => (used 0).mp (pure a ha pos ((used _).mpr h))
    have apart : (0:Fin 4) ≠ ordinaryPort i := by fin_cases i <;> decide
    have same (x : Site n m) : 4 ≤ (siteDist (natural a.1.src) x : ℝ) + siteDist (natural a.1.dst) x := by
      have e := siteDist_triangle (natural a.1.src) x (natural a.1.dst)
      rw [siteDist_symm x,natural_distance,sat.2 a ha pos] at e
      exact_mod_cast e
    rw [tag,tag]
    simp only [pay,flag]
    by_cases sh : ordinaryPort i=l ∨ ordinaryPort i=r
    · have root := purity sh
      have labels : (l=0 ∨ l=ordinaryPort i) ∧ (r=0 ∨ r=ordinaryPort i) := by
        rcases sh with e|e <;> rcases root with f|f
        · exact (apart (f.trans e.symm)).elim
        · exact ⟨Or.inr e.symm,Or.inl f.symm⟩
        · exact ⟨Or.inl f.symm,Or.inr e.symm⟩
        · exact (apart (f.trans e.symm)).elim
      rw [if_pos root,if_pos sh,if_pos labels.1,if_pos labels.2]
      linarith only [same (natural s)]
    · rw [if_neg sh]
      by_cases root : 0=l ∨ 0=r
      · rw [if_pos root]
        linarith only [Nat.cast_nonneg (α:=ℝ) (siteDist (natural a.1.src) (if l=0 ∨ l=ordinaryPort i then natural s else natural c)),
          Nat.cast_nonneg (α:=ℝ) (siteDist (natural a.1.dst) (if r=0 ∨ r=ordinaryPort i then natural s else natural c))]
      · have ll : ¬ (l=0 ∨ l=ordinaryPort i) := fun h => h.elim (fun u => root (Or.inl u.symm)) (fun u => sh (Or.inl u.symm))
        have rr : ¬ (r=0 ∨ r=ordinaryPort i) := fun h => h.elim (fun u => root (Or.inr u.symm)) (fun u => sh (Or.inr u.symm))
        rw [if_neg root,if_neg ll,if_neg rr]
        linarith only [same (natural c)])
  have arm := D.joined (0,false)
  rw [S.root] at arm
  have incident : (B.G.edge (P.edge 0)).1 = B.G.terminal s ∨ (B.G.edge (P.edge 0)).2 = B.G.terminal s := by
    rcases arm with e|e <;> simp [P,ports,slot,e]
  have full : load F (P.edge 0)=1 := by
    simpa only [B.one,Nat.cast_one] using incident_full_of_terminalLoad valid s (sat.1 s) _ incident
  change load F (P.edge (ordinaryPort i))=1/2 at half
  have amount : bill F pay=2 := by
    simp only [pay,hit,bill_add,bill_mul,load_flag,full,half]
    norm_num
  have lo := (S.deficit_bound F U valid sat).1
  change S.price U = -2 at sharp
  rw [sharp] at lo
  norm_num at lo
  have eq := lo.antisymm' (bound.1.trans_eq amount)
  refine ⟨eq,?_,?_⟩
  · exact bound.2 (eq.trans amount.symm)
  intro a ha pos off
  have row := bound.2 (eq.trans amount.symm) a ha pos
  rw [unpaid a.1 off] at row
  unfold routeDeficit at row
  rw [outside_restored S U (natural s) a.1 off] at row
  linarith only [row]

/-- Every positive path has nonnegative exterior deficit under the sharp
pure-half barrier. On a bypass the restored pin is geodesic. -/
theorem SingleArm.active_pure_routes (S : SingleArm D s) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (i : Fin 3) (c : Terminal n m)
    (sharp : S.price (barrierRow s c i) = -2)
    (half : load F ((ports D).edge (ordinaryPort i))=1/2)
    (pure : ∀ a∈F, 0<a.2 → a.1.uses ((ports D).edge (ordinaryPort i))=true →
      a.1.uses ((ports D).edge 0)=true) :
    S.deficit F (barrierRow s c i)=2 ∧ (∀ a∈F, 0<a.2 → 0 ≤ S.routeDeficit (barrierRow s c i) a.1) ∧
    ∀ a∈F, 0<a.2 → Outside (ports D) a.1.steps →
      pathLength (lengthOf (restoredPin S (barrierRow s c i) (natural s)).val) a.1 =
        (dist a.1.src a.1.dst : ℝ) := by
  obtain ⟨eq,account,bypass⟩ := S.active_pure_account F valid sat i c sharp half pure
  refine ⟨eq,?_,bypass⟩
  intro a ha pos
  rw [account a ha pos]
  by_cases h : a.1.uses ((ports D).edge (ordinaryPort i))=true
  · simp [h,pure a ha pos h]
  · cases u : a.1.uses ((ports D).edge 0) <;> simp [h,u]

/-- A sharp barrier on a pure half port has exterior deficit two, and
every positive path that bypasses the star is geodesic in its restored pin. -/
theorem SingleArm.active_pure_exact (S : SingleArm D s) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (i : Fin 3) (c : Terminal n m)
    (sharp : S.price (barrierRow s c i) = -2)
    (half : load F ((ports D).edge (ordinaryPort i))=1/2)
    (pure : ∀ a∈F, 0<a.2 → a.1.uses ((ports D).edge (ordinaryPort i))=true →
      a.1.uses ((ports D).edge 0)=true) :
    S.deficit F (barrierRow s c i)=2 ∧ ∀ a∈F, 0<a.2 → Outside (ports D) a.1.steps →
      pathLength (lengthOf (restoredPin S (barrierRow s c i) (natural s)).val) a.1 =
        (dist a.1.src a.1.dst : ℝ) := by
  obtain ⟨eq,_,bypass⟩ := S.active_pure_routes F valid sat i c sharp half pure
  exact ⟨eq,bypass⟩

/-- The two inactive sharp witnesses make the active port a pure half.
Thus its own sharp witness is exact on every positive bypass of the ABB star. -/
theorem SingleArm.abb_active_exact (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (caps : ∀ l, load F (D.arm (port l)) ≤ 1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (c b d : Terminal n m)
    (sb : dist s b=1) (sd : dist s d=1) (sharp_i : S.price (barrierRow s c i) = -2)
    (sharp_j : S.price (barrierRow s b j) = -2) (sharp_k : S.price (barrierRow s d k) = -2) :
    S.deficit F (barrierRow s c i)=2 ∧ ∀ a∈F, 0<a.2 → Outside (ports D) a.1.steps →
      pathLength (lengthOf (restoredPin S (barrierRow s c i) (natural s)).val) a.1 =
        (dist a.1.src a.1.dst : ℝ) := by
  obtain ⟨half,paths⟩ := S.abb_positive_turns F valid sat caps i j k ij ik jk b d sb sd sharp_j sharp_k
  have e : (ports D).edge (ordinaryPort i) = D.arm (port i) := by fin_cases i <;> rfl
  exact S.active_pure_exact F valid sat i c sharp_i (e ▸ half i)
    (fun a ha pos h => (paths a ha pos).1 (e ▸ h))

end
end Karzanov.DoubleClique.Island.ExteriorPrice
