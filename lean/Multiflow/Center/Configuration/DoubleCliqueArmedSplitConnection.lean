import Multiflow.Center.Configuration.DoubleCliqueArmedSplitSlack

/-! An exterior ordinary connection between two ports excludes equality in
the three-child bound: one of the two cross pairings merges at their common
label with exactly its shortcut cost. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

def ExteriorLink (D : FourFork G c v) (p q : Fin G.nV) : Prop :=
  ∃ e, IsOrdinaryEdge G e ∧ e ∉ D.armSet ∧ G.Joins e p q

private theorem constant_on_path (D : FourFork G c v) (f : Pinned G)
    (eq : ∀ e, IsOrdinaryEdge G e → e ∉ D.armSet → f.val (G.edge e).1 = f.val (G.edge e).2)
    {a b : Fin G.nV} (path : Relation.ReflTransGen (ExteriorLink D) a b) : f.val a = f.val b := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,ord,away,join⟩ := step
    have boundary := eq e ord away
    apply ih.trans
    rcases join with h|h <;> simp_all

private theorem same_across_rows (D : FourFork G c v) (f : Pinned D.network)
    (i j : FourPorts) (rows : i.1 ≠ j.1) (eq : D.asRows.portLabel f i = D.asRows.portLabel f j) :
    ∃ z, D.asRows.starCharge f z = D.asRows.chordCharge f := by
  let L := D.asRows.portLabel f
  let z := L i
  have hj : L j = z := eq.symm
  have meets (k : Fin 2) : ∃ b, L (k,b) = z := by
    rcases (show k = i.1 ∨ k = j.1 by omega) with rfl|rfl
    · exact ⟨i.2,rfl⟩
    · exact ⟨j.2,hj⟩
  have row (k : Fin 2) : (∑ b : Bool, siteDist z (L (k,b))) = siteDist (L (k,false)) (L (k,true)) := by
    obtain ⟨b,agrees⟩ := meets k
    have zz := (siteDist_eq_zero z z).mpr rfl
    cases b <;> simp only [Fintype.sum_bool,agrees,zz,zero_add,add_zero]
    exact siteDist_symm _ _
  refine ⟨z,?_⟩
  unfold ForkRows.starCharge ForkRows.chordCharge
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun k _ => row k)

private theorem recover (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (σ : Equiv.Perm FourPorts) (f : Pinned (D.permuted σ).network) (i j : FourPorts)
    (rows : (σ.symm i).1 ≠ (σ.symm j).1)
    (eq : (extension D σ f).val (D.neighbor i) = (extension D σ f).val (D.neighbor j)) :
    terminalCeiling B.G B.c ≤ pinnedCost (D.permuted σ).capacity f := by
  let A := D.permuted σ
  have labelAt (k : FourPorts) : A.asRows.portLabel f (σ.symm k) = (extension D σ f).val (D.neighbor k) := by
    have q : (extension D σ f).val (D.neighbor (σ (σ.symm k))) = A.asRows.portLabel f (σ.symm k) := by
      rw [extension,A.asRows.replacement_off f .center _ (D.away _)]
      rfl
    simpa using q.symm
  obtain ⟨z,matchCost⟩ := same_across_rows A f _ _ rows (by rw [labelAt,labelAt,eq])
  have price := A.asRows.price_replacement f z
  rw [matchCost] at price
  obtain ⟨S,feas,sat⟩ := B.saturated
  have ge := weakDuality (pinned_admissible _ (A.asRows.replacement f z).property) feas
  rw [(ceiling_iff_saturated feas).mpr sat] at ge
  change _ ≤ pinnedCost B.c (A.asRows.replacement f z) at ge
  change _ = 2 * pinnedCost A.capacity f + _ at price
  change _ ≤ pinnedCost A.capacity f
  linarith

/-- If two distinct ports are joined by exterior ordinary edges, all
three integral losses are exactly one in units of the terminal metric. -/
theorem unit_losses_on_exterior_connection (B : CenterCase n m centerOrigin) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j : FourPorts) (ne : i ≠ j)
    (path : Relation.ReflTransGen (ExteriorLink D) (D.neighbor i) (D.neighbor j)) :
    ∃ (f : Pinned (D.permuted (Equiv.refl _)).network) (g : Pinned (D.permuted uncross).network)
      (h : Pinned (D.permuted outsidePair).network),
      f ∈ minimizers _ (D.permuted (Equiv.refl _)).capacity ∧ g ∈ minimizers _ (D.permuted uncross).capacity ∧
      h ∈ minimizers _ (D.permuted outsidePair).capacity ∧
      pinnedCost (D.permuted (Equiv.refl _)).capacity f + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted uncross).capacity g + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted outsidePair).capacity h + 1 = terminalCeiling B.G B.c := by
  obtain ⟨a,f,X,ha,_,mf,fx,ca,_⟩ := B.split_certificate (D.permuted (Equiv.refl _)) (dual _)
  obtain ⟨b,g,Y,hb,_,mg,gy,cb,_⟩ := B.split_certificate (D.permuted uncross) (dual _)
  obtain ⟨d,h,Z,hd,_,mh,hz,cd,_⟩ := B.split_certificate (D.permuted outsidePair) (dual _)
  rw [fx] at ca
  rw [gy] at cb
  rw [hz] at cd
  obtain ⟨S,feas,sat⟩ := B.saturated
  have bound := three_child_costs D B.one S feas 1 le_rfl (fun i => by simpa [B.one] using feas.2 (D.arm i)) f g h
  rw [(ceiling_iff_saturated feas).mpr sat] at bound
  have different : 3 * terminalCeiling B.G B.c ≠
      pinnedCost (D.permuted (Equiv.refl _)).capacity f +
      pinnedCost (D.permuted uncross).capacity g + pinnedCost (D.permuted outsidePair).capacity h + 4 := by
    intro high
    have flat := flat_exterior_of_equality B D (dual _) f g h high
    have possibilities : ∀ p q : FourPorts, p ≠ q → p.1 ≠ q.1 ∨ (uncross.symm p).1 ≠ (uncross.symm q).1 := by decide +kernel
    rcases possibilities i j ne with rows | rows
    · have price := recover B D (Equiv.refl _) f i j rows
        (constant_on_path D _ (fun e ord off => (flat e ord off).1) path)
      have pos : (0:ℝ) < a := by exact_mod_cast ha
      linarith only [price,ca,pos]
    · have price := recover B D uncross g i j rows
        (constant_on_path D _ (fun e ord off => (flat e ord off).2.1) path)
      have pos : (0:ℝ) < b := by exact_mod_cast hb
      linarith only [price,cb,pos]
  have strict : ((a:ℝ) + b + d) < 4 := by
    rcases lt_or_eq_of_le bound with low|eq
    · linarith
    · exfalso
      apply different
      simpa using eq
  have small : a+b+d < 4 := by exact_mod_cast strict
  obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=1 ∧ d=1 := by omega
  exact ⟨f,g,h,mf,mg,mh,by simpa using ca,by simpa using cb,by simpa using cd⟩

end
end Multiflow.DoubleClique.Island.CenterSplit