import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitCapacities
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver

/-! The three critical links each save two units on the positive routes
of a common original optimum. Two physical arms cannot pay for all
three savings. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit SplitMetric ExteriorPrice PriceFour.Mixed
open private routeCharge stock_charge_le invoice_bound from Multiflow.Center.Forks.DoubleCliqueNaturalForkLinkTraffic
open private turn_le_charge from Multiflow.Center.Forks.DoubleCliqueNaturalForkLinkGeodesics
open private through_paired from Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitCapacities
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private slices from Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private noncomputable def saving (D : FourFork G c v) (h : Pinned G) (q : Fin 2 → Site n m)
    (p : Route G) : ℝ := 2*(dist p.src p.dst : ℝ) + routeCharge D h q p * (-1) + crossingFlag D p * 2

private theorem CriticalLink.saving_ge_two {D : FourFork G c v} {f : Pinned G} {s : Terminal n m}
    (E : CriticalLink D f s) (one : ∀ e, c e=1) (F : Stock G) (valid : Feasible G c F)
    (tight : value F=pinnedCost c f) (unit : E.capacity=1) : 2≤bill F (saving D E.exterior E.sites) := by
  have upper := stock_charge_le D one F valid E.exterior E.sites
  have cost := E.sharp
  have d2 : (siteDist (E.sites 0) (E.sites 1):ℝ)=2 := by exact_mod_cast E.unit_span unit
  simp only [linkedCost,unit,Nat.cast_one,d2] at cost upper
  change 2≤bill F (fun p => 2*(dist p.src p.dst:ℝ) + routeCharge D E.exterior E.sites p * (-1) + crossingFlag D p*2)
  simp only [bill_add,bill_reward,bill_mul]
  change _ ≤ 2*value F + _ * (-1) + crossingLoad D F * 2
  linarith only [upper,cost,tight]

private theorem passing_flag (D : FourFork G c v) (p : Route G) (i j : Fin 4)
    (T : Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j)
    (q : Fin 2 → Site n m) (span : siteDist (q 0) (q 1)=2) :
    crossingFlag D p * 2 = d (q (slot i).1) (q (slot j).1) := by
  have hit (k : Fin 4) : p.uses ((ports D).edge k) = decide (k=i ∨ k=j) := by
    have h := use_iff (D.arm.injective.comp slot_bijective.1) p T k
    by_cases z : k=i ∨ k=j <;> simp_all
  change (if (p.uses ((ports D).edge 0) || p.uses ((ports D).edge 1)) &&
    (p.uses ((ports D).edge 2) || p.uses ((ports D).edge 3)) then (1:ℝ) else 0) * 2 = _
  rw [hit,hit,hit,hit]
  have self (k : Fin 2) : d (q k) (q k)=0 := by simp [d,siteDist_eq_zero]
  have go : d (q 0) (q 1)=2 := by unfold d; exact_mod_cast span
  have back : d (q 1) (q 0)=2 := by simpa only [d,siteDist_symm (q 1) (q 0)] using go
  fin_cases i <;> fin_cases j <;> norm_num [slot,self,go,back] <;> decide

private theorem through_saving (D : FourFork G c v) (p : Route G) (i j : Fin 4) (ne : i≠j)
    (T : Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j)
    (h : Pinned G) (q : Fin 2 → Site n m) (span : siteDist (q 0) (q 1)=2) :
    saving D h q p ≤ 2*(dist p.src p.dst : ℝ) - d (natural p.src) (q (slot i).1) - d (q (slot j).1) (natural p.dst) := by
  have low := turn_le_charge D h q p i j ne T
  unfold saving
  rw [passing_flag D p i j T q span]
  linarith only [low]

private theorem center_interval (B : LinkObstruction n m) (z : Route B.graph × ℝ) (mem : z ∈ B.stock)
    (pos : 0<z.2) (i j : Fin 4) (T : Through (P:=ports B.fork)
      (s:=B.graph.terminal z.1.src) (t:=B.graph.terminal z.1.dst) z.1.steps i j) :
    dist z.1.src B.root + dist B.root z.1.dst = dist z.1.src z.1.dst := by
  have geo := tight_of_positive_weight (pinned_admissible B.pin.val B.pin.property) B.optimal.1 B.tight z mem pos
  have low := (slices (ports B.fork) B.pin z.1 T geo).2.2
  change d (natural z.1.src) (B.pin.val B.vertex) + d (B.pin.val B.vertex) (natural z.1.dst) ≤ _ at low
  simp only [B.here,d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] at low
  have up : dist z.1.src B.root + dist B.root z.1.dst ≤ dist z.1.src z.1.dst := by
    exact_mod_cast (show (dist z.1.src B.root : ℝ) + dist B.root z.1.dst ≤ dist z.1.src z.1.dst by linarith)
  have tri := siteDist_triangle (natural z.1.src) (natural B.root) (natural z.1.dst)
  simp only [natural_distance] at tri
  omega

/-- A finite geometric inequality on all geodesic terminal pairs rules
out a physical obstruction. The two charged arms may coincide. -/
theorem LinkObstruction.false_of_two_port_credit (B : LinkObstruction n m) (P Q : Fin 4)
    (rows : ∀ i j : Fin 4, i≠j → ∀ a b : Terminal n m, a≠b →
      dist a B.root + dist B.root b=dist a b →
      (∑ k : Fin 3, (2*(dist a b : ℝ) - siteDist (natural a) ((B.critical k).sites (pairSide k i))
        - siteDist ((B.critical k).sites (pairSide k j)) (natural b))) ≤
      (if P=i ∨ P=j then 2 else 0) + (if Q=i ∨ Q=j then 2 else 0)) : False := by
  let D := B.fork
  let F := B.stock
  let save (k : Fin 3) := saving (D.permuted (pairing k)) (B.critical k).exterior (B.critical k).sites
  let toll (p : Route B.graph) := single (mark (ports D) p) P * 2 + single (mark (ports D) p) Q * 2
  have point (z) (mem : z∈F) (pos : 0<z.2) : (∑ k : Fin 3, save k z.1) ≤ toll z.1 := by
    rcases decompose (ports D) (covers_ports D B.unit) z.1.steps z.1.walksTo z.1.simple
      (D.ordinary _).symm (D.ordinary _).symm with off|⟨i,j,ne,⟨T⟩⟩
    · have no (b : FourPorts) : z.1.uses (D.arm b)=false := by
        obtain ⟨l,rfl⟩ := slot_bijective.2 b
        exact Bool.eq_false_iff.mpr fun h => off _ (List.contains_iff_mem.mp h) ⟨l,rfl⟩
      have each (a : Fin 3) : save a z.1 ≤ 0 := by
        let H := D.permuted (pairing a)
        have base := invoice_bound H B.unit (B.critical a).exterior (B.critical a).sites z.1
        change _ ≤ routeCharge H _ _ z.1 at base
        have flag : crossingFlag H z.1=0 := by
          change (if (z.1.uses (D.arm _) || z.1.uses (D.arm _)) && (z.1.uses (D.arm _) || z.1.uses (D.arm _))
            then (1:ℝ) else 0)=0
          simp [no]
        change 2 * _ + routeCharge H _ _ z.1 * (-1) + crossingFlag H z.1 * 2 ≤ 0
        rw [flag]; linarith only [base]
      have nonneg : 0≤ toll z.1 := by dsimp [toll,single]; split_ifs <;> norm_num
      exact (Finset.sum_nonpos fun k _ => each k).trans nonneg
    · have actual (k : Fin 3) : save k z.1 ≤ 2*(dist z.1.src z.1.dst:ℝ) -
          siteDist (natural z.1.src) ((B.critical k).sites (pairSide k i)) -
          siteDist ((B.critical k).sites (pairSide k j)) (natural z.1.dst) := by
        have inj : ∀ a : Fin 3, Function.Injective (pairedPort a) := by unfold Function.Injective; decide +kernel
        exact through_saving _ _ _ _ ((inj k).ne ne) (through_paired D k T).some _ _
          ((B.critical k).unit_span (B.all_unit k))
      have w := (Finset.sum_le_sum (fun k _ => actual k)).trans
        (rows i j ne _ _ z.1.distinct (center_interval B z mem pos i j T))
      have port (k : Fin 4) : single (mark (ports D) z.1) k * 2 = if k=i ∨ k=j then 2 else 0 := by
        have use := use_iff (D.arm.injective.comp slot_bijective.1) z.1 T k
        by_cases h : k=i ∨ k=j <;> simp_all [single,mark]
      simpa only [toll,port] using w
  have sum := bill_mono_on F B.optimal.1.1 (fun p => ∑ k : Fin 3, save k p) toll point
  change bill F (fun p => ∑ k : Fin 3, save k p) ≤ bill F (fun p => single (mark (ports D) p) P * 2 + single (mark (ports D) p) Q * 2) at sum
  simp only [Fin.sum_univ_three,bill_add,bill_mul,measure_port] at sum
  have fits (k) : load F ((ports D).edge k)≤1 := by simpa only [B.unit,Nat.cast_one] using B.optimal.1.2 ((ports D).edge k)
  have paid (k) : 2≤bill F (save k) := (B.critical k).saving_ge_two B.unit F B.optimal.1 B.tight (B.all_unit k)
  linarith only [sum,paid 0,paid 1,paid 2,fits P,fits Q]

/-- Natural-number form of the same two-port certificate. -/
theorem LinkObstruction.false_of_two_port_bound (B : LinkObstruction n m) (P Q : Fin 4)
    (rows : ∀ i j : Fin 4, i≠j → ∀ a b : Terminal n m, a≠b →
      dist a B.root + dist B.root b=dist a b →
      6*dist a b ≤ (∑ k : Fin 3, (siteDist (natural a) ((B.critical k).sites (pairSide k i)) +
        siteDist ((B.critical k).sites (pairSide k j)) (natural b))) +
      (if P=i ∨ P=j then 2 else 0) + (if Q=i ∨ Q=j then 2 else 0)) : False := by
  apply B.false_of_two_port_credit P Q
  intro i j ne a b ab geodesic
  have low := (Nat.cast_le (α:=ℝ)).mpr (rows i j ne a b ab geodesic)
  simp only [Fin.sum_univ_three,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ite,Nat.cast_zero] at low ⊢
  linarith only [low]

end Multiflow.DoubleClique.Island.NaturalFork
