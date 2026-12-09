import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPorts

/-! A saturated stock cannot use a fixed port pair in lockstep at a
minimal four-star. Cutting every positive route across that matching
would price the corresponding genuine child at least at the ceiling. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterSplit.Locked
noncomputable section
open scoped Classical
open Finset SplitMetric
open Rooted (edgeMetric pathSum)
open private d_nonneg d_triangle d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private shape chain from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private stock_bound from Multiflow.Center.Configuration.DoubleCliqueArmedSplitThird
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def payment (L : Labels n m) (i : Fin 4) : ℝ :=
  (if i=0 then d (L 0) (L 1) else 0) + (if i=2 then d (L 2) (L 3) else 0)

private theorem paired (L : Labels n m) (i j : Fin 4) (ne : i ≠ j)
    (same : (0=i ∨ 0=j) ↔ (1=i ∨ 1=j)) :
    d (L i) (L j) ≤ payment L i + payment L j := by
  have a := d_symm (L 1) (L 0)
  have b := d_symm (L 3) (L 2)
  fin_cases i <;> fin_cases j <;> simp_all [payment]

private def voucher (P : Ports G) (g : Pinned G) (e : Fin G.nE) : ℝ :=
  let l := fun i => g.val (P.neighbor i)
  toll P g.val e + (if e=P.edge 0 then d (l 0) (l 1) else 0) +
    (if e=P.edge 2 then d (l 2) (l 3) else 0)

private theorem voucher_arm (P : Ports G) (g : Pinned G) (inj : Function.Injective P.edge) (i : Fin 4) :
    voucher P g (P.edge i) = payment (fun j => g.val (P.neighbor j)) i := by
  have hit : P.edge i ∈ Set.range P.edge := ⟨i,rfl⟩
  simp [voucher,toll,payment,hit,inj.eq_iff]

private theorem voucher_out (P : Ports G) (g : Pinned G) (xs : PhysicalSteps G) (out : Outside P xs) :
    pathSum (voucher P g) xs = pathSum (edgeMetric g) xs := by
  unfold pathSum
  congr 1
  apply List.map_congr_left
  intro e he
  have off := out e he
  have away (i) : e ≠ P.edge i := fun eq => off ⟨i,eq.symm⟩
  simp [voucher,toll,off,away,edgeMetric]

private theorem use_iff {P : Ports G} (inj : Function.Injective P.edge) (p : Route G) {i j : Fin 4}
    (T : Through (P := P) (s := G.terminal p.src) (t := G.terminal p.dst) p.steps i j) (k : Fin 4) :
    p.uses (P.edge k) = true ↔ (k=i ∨ k=j) := by
  have noL : P.edge k ∉ T.head.map Prod.fst := fun h => T.leftOutside _ h ⟨k,rfl⟩
  have noR : P.edge k ∉ T.tail.map Prod.fst := fun h => T.rightOutside _ h ⟨k,rfl⟩
  change (p.steps.map Prod.fst).contains (P.edge k) = true ↔ _
  rw [List.contains_iff_mem,T.list_eq]
  simp [noL,noR,inj.eq_iff]

private theorem route (D : FourFork G c v) (one : ∀ e, c e = 1) (g : Pinned G) (p : Route G)
    (same : p.uses ((ports D).edge 0) = true ↔ p.uses ((ports D).edge 1) = true) :
    2 * (dist p.src p.dst : ℝ) ≤ pathSum (voucher (ports D) g) p.steps := by
  let P := ports D
  let L := atPorts D g
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have price : d (natural p.src) (natural p.dst) = 2 * (dist p.src p.dst : ℝ) := by
    unfold d
    exact_mod_cast natural_distance p.src p.dst
  rw [←price]
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm
    with out | ⟨i,j,ne,⟨T⟩⟩
  · rw [voucher_out _ _ _ out]
    simpa only [g.property] using chain g p.steps p.walksTo
  · have sides := paired L i j ne ((use_iff inj p T 0).symm.trans (same.trans (use_iff inj p T 1)))
    rw [shape T,voucher_arm _ _ inj,voucher_arm _ _ inj,voucher_out P g _ T.leftOutside,voucher_out P g _ T.rightOutside]
    have a := chain g T.head T.left
    have b := chain g T.tail T.right
    rw [g.property] at a b
    have mid := d_triangle (natural p.src) (L i) (natural p.dst)
    have tail := d_triangle (L i) (L j) (natural p.dst)
    change _ ≤ pathSum (edgeMetric g) T.head + payment L i + payment L j + pathSum (edgeMetric g) T.tail
    change d (natural p.src) (L i) ≤ _ at a
    change d (L j) (natural p.dst) ≤ _ at b
    linarith only [sides,a,b,mid,tail]

theorem fixed_pair_value (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (F : Stock B.G) (feas : Feasible B.G B.c F)
    (same : ∀ z ∈ F, 0<z.2 → (z.1.uses (D.arm (0,false)) = true ↔ z.1.uses (D.arm (0,true)) = true)) :
    value F + 1 ≤ terminalCeiling B.G B.c := by
  let σ := Equiv.refl (Fin 2 × Bool)
  obtain ⟨p,S,_,_,eq,loss⟩ := B.every_split_unit_loss (D.permuted σ) dual
  let g := extension D σ p
  let P := ports D
  let L := atPorts D g
  have lower := stock_bound F (voucher P g) feas.1 (fun z h pos => route D B.one g z.1 (same z h pos))
  have nn (e) : 0 ≤ voucher P g e := by
    unfold voucher toll
    split_ifs <;> dsimp only [d] <;> positivity
  have le : (∑ e, voucher P g e * load F e) ≤ ∑ e, voucher P g e * (B.c e : ℝ) :=
    sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (feas.2 e) (nn e))
  have cost : (∑ e, voucher P g e * (B.c e : ℝ)) =
      outsideCharge D g + d (L 0) (L 1) + d (L 2) (L 3) := by
    simp only [voucher,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,B.one,Nat.cast_one,mul_one]
    unfold outsideCharge
    simp only [B.one,Nat.cast_one,one_mul]
    rfl
  have labelAt (i : FourPorts) : (D.permuted σ).asRows.portLabel p i = g.val (D.neighbor i) := by
    rw [show g = (D.permuted σ).asRows.replacement p .center from rfl,(D.permuted σ).asRows.replacement_off _ _ _ (D.away _)]
    rfl
  have chord : ((D.permuted σ).asRows.chordCharge p : ℝ) = d (L 0) (L 1) + d (L 2) (L 3) := by
    simp only [ForkRows.chordCharge,Fin.sum_univ_two,Nat.cast_add,labelAt]
    rfl
  have exact := charge_eq D σ p
  rw [chord] at exact
  change outsideCharge D g + _ = _ at exact
  linarith only [eq,loss,exact,lower,le,cost]

theorem no_fixed_pair (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (same : ∀ z ∈ F, 0<z.2 → (z.1.uses (D.arm (0,false)) = true ↔ z.1.uses (D.arm (0,true)) = true)) :
    False := by
  have bound := fixed_pair_value B D dual F feas same
  rw [(ceiling_iff_saturated feas).mpr sat] at bound
  linarith

end
end Multiflow.DoubleClique.Island.CenterSplit.Locked
