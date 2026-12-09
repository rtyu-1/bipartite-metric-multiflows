import Multiflow.Center.Forks.DoubleCliqueNaturalForkColors
import Multiflow.Center.Forks.DoubleCliqueNaturalForkMatching
import Multiflow.Center.Forks.DoubleCliqueNaturalForkSubdivision
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourCharges

/-! Splitting off a naturally labeled ordinary site with four positively
priced arms. The real optimum survives one of the three physical pairings. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit SplitMetric
open Rooted (pathSum edgeMetric)
open private d_symm d_triangle d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private chain shape from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def index (i : FourPorts) : Fin 4 :=
  if i.1=0 then (if i.2 then 1 else 0) else (if i.2 then 3 else 2)

private theorem choose_pairing (b : Fin 4 → Terminal n m)
    (h : (b 0 ≠ b 1 ∧ b 2 ≠ b 3) ∨ (b 0 ≠ b 2 ∧ b 1 ≠ b 3) ∨ (b 0 ≠ b 3 ∧ b 1 ≠ b 2)) :
    ∃ σ : Equiv.Perm FourPorts, (σ = Equiv.refl _ ∨ σ = uncross ∨ σ = outsidePair) ∧
      ∀ i : Fin 2, b (index (σ (i,false))) ≠ b (index (σ (i,true))) := by
  rcases h with ⟨a,h⟩|⟨a,h⟩|⟨a,h⟩
  · exact ⟨_,Or.inl rfl, by intro i; fin_cases i <;> first | exact a | exact h⟩
  · exact ⟨_,Or.inr (Or.inl rfl), by intro i; fin_cases i <;> first | exact a | exact h⟩
  · exact ⟨_,Or.inr (Or.inr rfl), by intro i; fin_cases i <;> first | exact a | exact h.symm⟩

private theorem same_bank (s a b : Terminal n m) (ha : dist s a=1) (hb : dist s b=1)
    (ne : a≠b) : dist a b=2 := by
  cases s <;> cases a <;> cases b <;> simp_all [dist] <;> split_ifs at * <;> simp_all

set_option maxHeartbeats 600000 in
private theorem price_pairing (D : FourFork G c v) (one : ∀ e, c e=1) (F : Stock G)
    (valid : Feasible G c F) (b : Fin 4 → Terminal n m) (s : Terminal n m)
    (opp : ∀ i, dist s (b i)=1) (full : ∀ i, load F ((ports D).edge i)=1)
    (names : NamedTurns D F b) (σ : Equiv.Perm FourPorts)
    (pairs : ∀ i : Fin 2, b (index (σ (i,false))) ≠ b (index (σ (i,true))))
    (p : Pinned (D.permuted σ).network) : value F ≤ pinnedCost (D.permuted σ).capacity p := by
  let P := ports D
  let g := extension D σ p
  let L := atPorts D g
  let K (i : Fin 4) := 2 - d (natural (b i)) (L i)
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have pay := charge_four_legs D g K F valid (by
    intro z mem pos
    rcases decompose P (covers_ports D one) _ z.1.walksTo z.1.simple (D.ordinary _).symm (D.ordinary _).symm
      with off|⟨i,j,_,⟨T⟩⟩
    · rw [legPrice_off _ _ _ _ off]
      have low := chain g z.1.steps z.1.walksTo
      simpa only [g.property,d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] using low
    · obtain ⟨src,dst⟩ := names z mem pos i j T
      have a := chain g T.head T.left
      have h := chain g T.tail T.right
      rw [g.property,congrArg natural src] at a
      rw [g.property,congrArg natural dst,d_symm] at h
      change d (natural (b i)) (L i) ≤ _ at a
      change d (natural (b j)) (L j) ≤ _ at h
      have lim : (dist z.1.src z.1.dst : ℝ) ≤ 2 := by
        rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), Nat.cast_le]
        cases z.1.src <;> cases z.1.dst <;> simp [dist] <;> split <;> decide
      rw [shape T,legPrice_on _ _ _ inj,legPrice_on _ _ _ inj,
        legPrice_off _ _ _ _ T.leftOutside,legPrice_off _ _ _ _ T.rightOutside]
      dsimp only [K]
      linarith only [a,h,lim])
  simp only [full,mul_one] at pay
  have shortcut (i : Fin 2) :
      K (index (σ (i,false))) + K (index (σ (i,true))) ≤
        d (L (index (σ (i,false)))) (L (index (σ (i,true)))) := by
    let a := index (σ (i,false))
    let h := index (σ (i,true))
    have dist_eq := same_bank s (b a) (b h) (opp a) (opp h) (pairs i)
    have far : d (natural (b a)) (natural (b h)) = 4 := by simp [d,natural_distance,dist_eq]
    have x := d_triangle (natural (b a)) (L a) (natural (b h))
    have y := d_triangle (L a) (L h) (natural (b h))
    rw [far] at x
    rw [d_symm (L h)] at y
    change 2-d (natural (b a)) (L a) + (2-d (natural (b h)) (L h)) ≤ d (L a) (L h)
    linarith only [x,y]
  have sumK : (∑ i : Fin 4, K i) = ∑ i : Fin 2, (K (index (σ (i,false))) + K (index (σ (i,true)))) := by
    calc
      _ = ∑ j : FourPorts, K (index j) := by
        simp only [Fin.sum_univ_four,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
        change K 0 + K 1 + K 2 + K 3 = (K 1 + K 0) + (K 3 + K 2)
        ring
      _ = ∑ j : FourPorts, K (index (σ j)) := (Equiv.sum_comp σ (fun j => K (index j))).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_bool,add_comm]
  have decode : ∀ j : FourPorts, slot (index j) = j := by decide +kernel
  have label (j : FourPorts) : (D.permuted σ).asRows.portLabel p j = L (index (σ j)) := by
    change _ = g.val (D.neighbor (slot (index (σ j))))
    rw [decode]
    dsimp only [g,extension]
    rw [(D.permuted σ).asRows.replacement_off p .center _ (D.away _)]
    rfl
  have chord : ((D.permuted σ).asRows.chordCharge p : ℝ) =
      ∑ i : Fin 2, d (L (index (σ (i,false)))) (L (index (σ (i,true)))) := by
    simp only [ForkRows.chordCharge,Nat.cast_sum,label,d]
  have sh := Finset.sum_le_sum fun i (_ : i∈Finset.univ) => shortcut i
  have priced := charge_eq D σ p
  change outsideCharge D g + _ = _ at priced
  rw [chord] at priced
  rw [sumK] at pay
  linarith only [pay,priced,sh]

/-- At a natural label, positivity on each of the four arms suffices for
Hirai's real splitting conclusion. The same physical pairing works for
every optimal stock. -/
theorem singleSplittableFork_of_positive (D : FourFork G c v) (one : ∀ e, c e=1)
    (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned G) (minim : f ∈ minimizers G c)
    (s : Terminal n m) (here : f.val v=natural s)
    (positive : ∀ i : Fin 4, 0 < lengthOf f.val ((ports D).edge i)) :
    SingleSplittableFork G c v := by
  obtain ⟨_,_,F,best,_⟩ := all_minimizers_price c (dual G)
  have price := tight_at_minimizer c (dual G) best minim
  obtain ⟨b,opp,full,names⟩ := arm_colors D one f s here positive F best.1 price
  obtain ⟨σ,_,pairs⟩ := choose_pairing b (matching_names D one F best.1.1 b full names)
  exact single_of_child_prices (D.permuted σ) dual f (fun p =>
    price.symm.le.trans (price_pairing D one F best.1 b s opp full names σ pairs p))

end Multiflow.DoubleClique.Island.NaturalFork
