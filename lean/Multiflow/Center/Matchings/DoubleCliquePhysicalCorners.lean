import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFour
import Multiflow.Center.Configuration.DoubleCliqueArmedSplitUnit

/-! The biased corner and the four-half-shortcut comparison on one indexed
network. The old complete split uses the two surviving fork chords. The
other two chords are added on the same survivor vertices. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open Finset
open private d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private weightedLength interchange value_le_weighted tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
variable (D : FourFork G c v)

/-- Port positions are (w, uᵢ) in the first fork row and (b, uⱼ) in the second. -/
def port (k : Fin 2) (b : Bool) : Fin D.network.nV :=
  Fintype.equivFin (ForkRows.Survivor v) ⟨D.neighbor (k,b),D.away _⟩

private theorem old_chord (k : Fin 2) :
    D.network.edge (k.natAdd G.nE) = (port D k false,port D k true) := by
  simp [FourFork.network,FourFork.asRows,ForkRows.network,ForkRows.leg,ForkRows.chord,port]

/-- The additional records are wuⱼ and buᵢ. Their endpoint indices
belong to the very same survivor graph as the original split. -/
def network : Network n m where
  nV := D.network.nV
  nE := D.network.nE + 2
  terminal := D.network.terminal
  terminal_injective := D.network.terminal_injective
  edge := Fin.addCases D.network.edge (fun k => if k = 0 then
    (port D 0 false,port D 1 true) else (port D 1 false,port D 0 true))

def capacity (ai bj aj bi : ℝ) : Fin (network D).nE → ℝ :=
  Fin.addCases (Fin.addCases (fun j : Fin G.nE => (D.capacity (j.castAdd 2) : ℝ))
    (fun k : Fin 2 => if k = 0 then ai else bj))
    (fun k : Fin 2 => if k = 0 then aj else bi)

def biased (p : ℝ) := capacity D p (1/2) 0 (1/2)
def common := capacity D (1/2) (1/2) (1/2) (1/2)

def fee (g : Pinned D.network) (row col : Fin 2) : ℕ :=
  siteDist (g.val (port D row false)) (g.val (port D col true))

def price (g : Pinned D.network) (q : Fin (network D).nE → ℝ) : ℝ :=
  ∑ e, lengthOf (G := network D) g.val e * q e

private def exterior (g : Pinned D.network) : ℝ :=
  ∑ e : Fin G.nE, lengthOf (G := D.network) g.val (e.castAdd 2) * (D.capacity (e.castAdd 2) : ℝ)

private theorem old_price (g : Pinned D.network) :
    pinnedCost D.capacity g = exterior D g + (fee D g 0 0 : ℝ)/2 + (fee D g 1 1 : ℝ)/2 := by
  change (∑ j : Fin (G.nE + 2), lengthOf (G := D.network) g.val j * (D.capacity j : ℝ)) = _
  rw [Fin.sum_univ_add,Fin.sum_univ_two]
  have c1 (j : Fin 2) : D.capacity (j.natAdd G.nE) = 1 := by simp [FourFork.capacity,ForkRows.capacity]
  simp only [c1,Nat.cast_one,mul_one]
  simp only [lengthOf,old_chord,exterior,fee]
  ring

theorem price_account (g : Pinned D.network) (ai bj aj bi : ℝ) :
    price D g (capacity D ai bj aj bi) = exterior D g + (fee D g 0 0 : ℝ)*ai/2 +
      (fee D g 1 1 : ℝ)*bj/2 + (fee D g 0 1 : ℝ)*aj/2 + (fee D g 1 0 : ℝ)*bi/2 := by
  change (∑ e : Fin (D.network.nE + 2), lengthOf (G := network D) g.val e * _) = _
  rw [Fin.sum_univ_add,Fin.sum_univ_two]
  change (∑ e : Fin (G.nE + 2), _) + _ = _
  rw [Fin.sum_univ_add,Fin.sum_univ_two]
  simp only [capacity,network,lengthOf,Fin.addCases_left,Fin.addCases_right,if_pos rfl,
    show (1:Fin 2) ≠ 0 by decide,if_false,if_true,old_chord,fee,exterior]
  ring

private theorem bias_le_common (p : ℝ) (hp : p ≤ 1/2) (e) : biased D p e ≤ common D e := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) e
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [biased,common,capacity]
    · fin_cases j <;> simp only [biased,common,capacity,Fin.addCases_left,Fin.addCases_right] <;> norm_num at *
      assumption
  · fin_cases j <;> norm_num [biased,common,capacity]

/-- At either capacity p = 1/2 or p = 1/3 on wuᵢ, the actual biased flow
pins the unit-split minimizer. Its exact common price is measured on all
four physical shortcuts, in the repository's undoubled objective units. -/
theorem corner_blocker {p Q : ℝ} (small : p ≤ 1/2)
    (g : Pinned D.network) (loss : pinnedCost D.capacity g + 1 = Q)
    (F : Stock (network D)) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (caps : ∀ e, load F e ≤ biased D p e) (reaches : Q ≤ value F) :
    fee D g 0 0 = 0 ∧ fee D g 1 1 = 0 ∧ fee D g 1 0 = 4 ∧
    price D g (biased D p) = Q ∧ value F = Q ∧
    4 * (price D g (common D) - Q) = (fee D g 0 1 : ℝ) ∧
    (∀ e, load F e ≤ common D e) ∧
    (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf (G := network D) g.val) z.1 =
      (dist z.1.src z.1.dst : ℝ)) := by
  let l := lengthOf (G := network D) g.val
  have adm : Admissible (network D) l := pinned_admissible (G := network D) g.val g.property
  have weak : value F ≤ price D g (biased D p) := realWeakDuality l adm F nn _ caps
  have old := old_price D g
  have hp := price_account D g p (1/2) 0 (1/2)
  have hc := price_account D g (1/2) (1/2) (1/2) (1/2)
  change price D g (biased D p) = _ at hp
  change price D g (common D) = _ at hc
  have diameter : (fee D g 1 0 : ℝ) ≤ 4 := d_le _ _
  have bound := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (fee D g 0 0) (α := ℝ))
  have ai0 : (fee D g 0 0 : ℝ) = 0 := by
    linarith only [weak,reaches,loss,old,hp,diameter,bound,
      Nat.cast_nonneg (fee D g 0 0) (α := ℝ),Nat.cast_nonneg (fee D g 1 1) (α := ℝ)]
  have bj0 : (fee D g 1 1 : ℝ) = 0 := by
    rw [ai0] at hp old
    linarith only [weak,reaches,loss,old,hp,diameter,Nat.cast_nonneg (fee D g 1 1) (α := ℝ)]
  have bi4 : (fee D g 1 0 : ℝ) = 4 := by
    rw [ai0,bj0] at hp old
    linarith only [weak,reaches,loss,old,hp,diameter]
  simp only [ai0,bj0,bi4] at hp old hc
  have tight : price D g (biased D p) = Q := by linarith only [hp,old,loss]
  have full := (weak.trans_eq tight).antisymm reaches
  refine ⟨by exact_mod_cast ai0,by exact_mod_cast bj0,by exact_mod_cast bi4,tight,full,
    by linarith only [hc,old,loss],fun e => (caps e).trans (bias_le_common D p small e),?_⟩
  apply tight_of_weighted_eq adm F nn
  apply (value_le_weighted adm F nn).antisymm
  rw [interchange,full,← tight]
  exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (caps e) (adm.1 e))

/-- For any specified ordering of the physical ports, obtain the blocker
from the failure of that complete split. The opposite arm is tied to
its true terminal in the original graph, not prescribed by a free label. -/
theorem CenterCase.physical_biased_corner (B : CenterCase n m centerOrigin) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H)
    (b : Terminal n m) (arm : D.neighbor (1,false) = B.G.terminal b)
    {p : ℝ} (small : p ≤ 1/2) (F : Stock (network D))
    (nn : ∀ z ∈ F, 0 ≤ z.2) (caps : ∀ e, load F e ≤ biased D p e)
    (reaches : terminalCeiling B.G B.c ≤ value F) :
    ∃ (g : Pinned D.network) (ξ : Terminal n m), g ∈ minimizers D.network D.capacity ∧
      dist b ξ = 2 ∧ g.val (port D 0 false) = natural ξ ∧
      g.val (port D 0 true) = natural ξ ∧ g.val (port D 1 true) = natural b ∧
      fee D g 1 0 = 4 ∧ value F = price D g (biased D p) ∧
      4 * (price D g (common D) - terminalCeiling B.G B.c) = (fee D g 0 1 : ℝ) := by
  obtain ⟨g,S,_,minim,eq,top⟩ := B.every_split_unit_loss D dual
  rw [eq] at top
  obtain ⟨a0,b0,far,tight,full,gap,_,_⟩ := corner_blocker D small g top F nn caps reaches
  have pin : port D 1 false = D.network.terminal b := by
    apply congrArg (Fintype.equivFin (ForkRows.Survivor x))
    exact Subtype.ext arm
  have fixed : g.val (port D 1 false) = natural b := pin ▸ g.property b
  have same := (siteDist_eq_zero _ _).mp a0
  have sink := (siteDist_eq_zero _ _).mp b0
  obtain ⟨r,ξ,hb,hξ,dist'⟩ := PriceFour.natural_pair far
  change g.val (port D 1 false) = natural r at hb
  rw [fixed] at hb
  have label : b = r := by cases b <;> cases r <;> simp_all [natural]
  exact ⟨g,ξ,minim,label ▸ dist',same.trans hξ,hξ,sink.symm.trans fixed,far,full.trans tight.symm,gap⟩

end
end Multiflow.DoubleClique.Island.PhysicalCorner
