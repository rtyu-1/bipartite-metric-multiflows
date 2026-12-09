import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyDebits
import Multiflow.Center.Configuration.DoubleCliqueUnarmedShaving
import Multiflow.Center.Configuration.DoubleCliqueCenterSplitPrice

/-! A quarter-tight star cannot occur at a minimal center obstruction.
The matched natural labels bound the two shortcut costs for every test
potential on the physical split. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open Finset
open private real_tight from Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryPaid
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

namespace FourFork
variable (D : FourFork G c v)

private theorem port_label (g : Pinned D.network) (i : FourPorts) :
    (D.asRows.replacement g .center).val (D.neighbor i) = D.asRows.portLabel g i :=
  D.asRows.replacement_off g _ _ (D.away _)

private theorem child_price (g : Pinned D.network) :
    2 * pinnedCost D.capacity g = 2 * D.exteriorScore (D.asRows.replacement g .center) +
      (D.asRows.chordCharge g : ℝ) := by
  let f := D.asRows.replacement g .center
  have eq := D.asRows.price_replacement g .center
  change 2 * pinnedCost c f + _ = 2 * pinnedCost D.capacity g + _ at eq
  rw [D.oldPrice_eq] at eq
  have cancel : 2 * D.starScore f = (D.asRows.starCharge g .center : ℝ) := by
    simp [starScore,D.length_arm,f,D.asRows.replacement_at,D.port_label,ForkRows.starCharge,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

private theorem debit_bound (τ : Pinned G) (g : Pinned D.network)
    (matchPorts : ∀ j : Fin 2, siteDist (τ.val (D.neighbor (j,false))) (τ.val (D.neighbor (j,true))) = 4) :
    2 * (3/4 : ℝ) * (∑ i, D.debit τ (D.asRows.replacement g .center) i) ≤
      (D.asRows.chordCharge g : ℝ) := by
  let f := D.asRows.replacement g .center
  have one (j : Fin 2) :
      2 * (3/4 : ℝ) * (D.debit τ f (j,true) + D.debit τ f (j,false)) ≤
        (siteDist (D.asRows.portLabel g (j,false)) (D.asRows.portLabel g (j,true)) : ℝ) := by
    let i := (j,false)
    let k := (j,true)
    let y (t : FourPorts) := τ.val (D.neighbor t)
    let x := D.asRows.portLabel g
    have a := siteDist_triangle (y i) (x i) (x k)
    have b := siteDist_triangle (y i) (x k) (y k)
    have eq : siteDist (y i) (y k) = 4 := matchPorts j
    rw [eq,siteDist_symm (x k) (y k)] at b
    have span : (4:ℝ) ≤ siteDist (y i) (x i) + (siteDist (x i) (x k) : ℝ) + siteDist (y k) (x k) := by
      exact_mod_cast (show 4 ≤ siteDist (y i) (x i) + siteDist (x i) (x k) + siteDist (y k) (x k) by omega)
    change 2 * (3/4:ℝ) * ((1 - (siteDist (y k) (f.val (D.neighbor k)) : ℝ)/2) +
      (1 - (siteDist (y i) (f.val (D.neighbor i)) : ℝ)/2)) ≤ (siteDist (x i) (x k) : ℝ)
    rw [D.port_label,D.port_label]
    change (4:ℝ) ≤ _ at span
    dsimp only [x] at span ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (siteDist (D.asRows.portLabel g i) (D.asRows.portLabel g k))]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.mul_sum, ForkRows.chordCharge,Nat.cast_sum]
  exact Finset.sum_le_sum (fun j _ => one j)

private theorem quarter_account (τ f : Pinned G) (F : Stock G) (cap : ∀ e,load F e ≤ c e)
    (full : ∀ i, load F (D.arm i) = 3/4) :
    ∑ e, D.signedPrice τ f e * load F e ≤ D.exteriorScore f + (3/4 : ℝ) * ∑ i, D.debit τ f i := by
  classical
  let w (e : Fin G.nE) := D.signedPrice τ f e * load F e
  change ∑ e, w e ≤ _
  rw [← sum_sdiff (subset_univ D.armSet)]
  apply add_le_add
  · apply sum_le_sum
    intro e he
    have neg : ¬ ∃ i, D.arm i = e := by
      rintro ⟨i,rfl⟩
      exact (mem_sdiff.mp he).2 (by simp [armSet])
    simpa only [w,signedPrice,dif_neg neg] using
      mul_le_mul_of_nonneg_left (cap e) ((pinned_admissible f.val f.property).1 e)
  · exact le_of_eq (by simp [armSet,w,full,Finset.mul_sum,mul_comm])

theorem tight_child_price (one : ∀ e, c e = 1) (τ : Pinned G)
    (matchPorts : ∀ j : Fin 2, siteDist (τ.val (D.neighbor (j,false))) (τ.val (D.neighbor (j,true))) = 4)
    (priced : ∀ i, lengthOf τ.val (D.arm i) = 1) (F : Stock G) (valid : Feasible G c F)
    (full : ∀ i, load F (D.arm i) = 3/4)
    (geo : ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf τ.val) z.1 = (dist z.1.src z.1.dst : ℝ))
    (g : Pinned D.network) : value F ≤ pinnedCost D.capacity g := by
  let f := D.asRows.replacement g .center
  have pay := D.signed_stock one τ f priced F valid.1 geo
  have cost := D.quarter_account τ f F valid.2 full
  have pair := D.debit_bound τ g matchPorts
  have child := D.child_price g
  dsimp only [f] at pay cost
  linarith

end FourFork

/-- The alternative at the tight quarter point supplies its own
matching and its own saturated real stock. Every order except the
chosen split may change its endpoint pairs. -/
theorem CenterCase.unarmed_two_sevenths (B : CenterCase n m centerOrigin)
    {w : Fin B.G.nV} (D : FourFork B.G B.c w)
    (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (dual : ∀ H : Network n m, PinnedDuality H) : ∃ F, B.StarStock D (2/7) F := by
  rcases B.unarmed_star_alternative D unarmed (dual B.G) with yes | ⟨τ,F,zcenter,stock,tight,_,_,best,full⟩
  · exact yes
  exfalso
  have starMin (s : Site n m) : 8 ≤ ∑ i, siteDist s (τ.val (D.neighbor i)) := by
    have h := best s
    simp only [FourFork.starScore,D.atSite_arm,← sum_div] at h
    exact_mod_cast (show (8:ℝ) ≤ ∑ i, (siteDist s (τ.val (D.neighbor i)) : ℝ) by linarith)
  obtain ⟨y,h,σ,paired⟩ := FourPorts.matching (fun i => τ.val (D.neighbor i)) starMin
  let P := D.permuted σ
  have eq (i : FourPorts) : τ.val (P.neighbor i) = natural (y (σ i)) := h _
  have priced (i : FourPorts) : lengthOf τ.val (P.arm i) = 1 := by
    rw [P.length_arm,zcenter,eq]
    cases y (σ i) <;> norm_num [natural,siteDist]
  have geo (z) (hz : z ∈ F) (hp : 0 < z.2) :
      pathLength (lengthOf τ.val) z.1 = (dist z.1.src z.1.dst : ℝ) :=
    real_tight _ (pinned_admissible τ.val τ.property) _ F stock.1.1 stock.2.2 tight.le hz hp
  obtain ⟨k,g,S,pos,_,_,score,loss,_⟩ := B.split_certificate P (dual P.network)
  have lower := P.tight_child_price B.one τ (fun j => by rw [eq,eq,natural_distance,paired])
    priced F stock.1 (fun i => full (σ i)) geo g
  have top := (ceiling_iff_saturated stock.1).mpr stock.2.1
  rw [top,← score] at lower
  have strict : (0:ℝ) < k := by exact_mod_cast pos
  linarith

end
end Multiflow.DoubleClique.Island
