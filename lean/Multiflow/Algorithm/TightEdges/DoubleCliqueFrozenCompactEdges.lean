import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBlocks
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortBudget
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget

/-! Solve frozen blocks on the actual live edge copies. Unit expansion at
unit capacity is an edge filter with an original-ID lookup. Its terminal
degrees are unchanged, and the sum of all copied edge tables in the physical
catalog is at most four times the original edge count. -/
namespace Multiflow.DoubleClique.Island.Frozen.CompactEdges

open CutParity LocalReports
open private sum_copies from Multiflow.Existence.InternalEdges.DoubleCliqueCutParity
open private once from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortBudget
open private handshaking from Multiflow.Optimization.Pricing.DoubleCliqueResidualQuerySize
open private fee_mono from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
open private toOld old_parent oldParent stock feasible score from Multiflow.Complexity.Arithmetic.DoubleCliqueUnitCopyRead
variable {n m : Nat} {G : Network n m} {B : Instance n m} {U : Component B.G B.c}
variable {fallback : Terminal n m}

abbrev graph (G : Network n m) (c : Fin G.nE → Nat) := UnitCopyRead.graph G c

theorem owner (c : Fin G.nE → Nat) (h : HasOwner G c) :
    HasOwner (graph G c) (fun _ => 1) := by
  simpa only [HasOwner,Tight,redMass,blueMass,graph,UnitCopyRead.degree_eq] using h

theorem degree_eight (c : Fin G.nE → Nat) (eight : DegreeEight G c) : DegreeEight (graph G c) (fun _=>1) := by
  intro v ord
  rw [UnitCopyRead.degree_eq]
  exact eight v ord

theorem saturates (c : Fin G.nE → Nat) (sat : Saturates G c) : Saturates (graph G c) (fun _=>1) := by
  obtain ⟨F,hF,full⟩ := sat
  obtain ⟨L,hL,valL⟩ := SaturatedUnitExpansion.lift_feasible G c F hF
  let s := toOld G c
  have inv (i) : UnitCopyRead.parent G c (s.symm i) = oldParent G c i := by
    simpa [s] using (old_parent G c (s.symm i)).symm
  let H := stock G s.symm inv L
  have valid : Feasible (graph G c) (fun _=>1) H := feasible G _ inv _ hL
  refine ⟨H,valid,(ceiling_iff_saturated valid).mp ?_⟩
  have eq : terminalCeiling (graph G c) (fun _=>1) = terminalCeiling G c := by
    unfold terminalCeiling
    exact Finset.sum_congr rfl fun t _ => congrArg (fun k : Nat => (k:ℝ)) (UnitCopyRead.degree_eq G c (G.terminal t))
  rw [eq,←(ceiling_iff_saturated hF).mpr full,←valL]
  exact score G _ inv _

private theorem local_mass (P : PhysicalBlock B U fallback) :
    (∑ i, P.caps i) = 2*∑ e : Fin B.G.nE,
      if (B.G.edge e).1∈U.val ∨ (B.G.edge e).2∈U.val then B.c e else 0 := by
  rw [sum_copies B.G U.val P.label]
  simp only [PhysicalBlock.caps,localCap,Equiv.symm_apply_apply,Fintype.sum_bool,two_mul,Finset.sum_add_distrib]

theorem catalog_edges (C : PhysicalBlock.Catalog B fallback) :
    (∑ i : Fin C.index.ids.length, let P := C.get (C.index.equiv i)
      (graph P.graph P.caps).nE) ≤ 4*B.G.nE := by
  let I := C.index
  let S (i : Fin I.ids.length) := (I.equiv i).val
  let take (e : Fin B.G.nE) (i : Fin I.ids.length) :=
    if (B.G.edge e).1∈S i ∨ (B.G.edge e).2∈S i then B.c e else 0
  have per (e : Fin B.G.nE) : ∑ i,take e i ≤ 2 := by
    have charge i : take e i ≤
        (if (B.G.edge e).1∈S i then 1 else 0)+(if (B.G.edge e).2∈S i then 1 else 0) := by
      by_cases a : (B.G.edge e).1∈S i <;> by_cases b : (B.G.edge e).2∈S i <;>
        simp [take,a,b,B.one e]
    have paid := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charge i)
    rw [Finset.sum_add_distrib] at paid
    exact paid.trans (Nat.add_le_add (once I _) (once I _))
  calc
    _ = 2*∑ i : Fin I.ids.length, ∑ e,take e i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [UnitCopyRead.edge_count,local_mass]
    _ = 2*∑ e : Fin B.G.nE, ∑ i,take e i := by rw [Finset.sum_comm]
    _ ≤ 2*∑ _e : Fin B.G.nE, 2 := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun e _ => per e)
    _ = _ := by simp;ring

/-- The original nonterminal slots also occur in at most one local block. -/
theorem catalog_ordinary (C : PhysicalBlock.Catalog B fallback) :
    (∑ i : Fin C.index.ids.length,(C.index.equiv i).val.card) ≤ B.G.nV := by
  have count (i : Fin C.index.ids.length) : (C.index.equiv i).val.card =
      ∑ v : Fin B.G.nV, if v∈(C.index.equiv i).val then 1 else 0 := by simp
  simp_rw [count]
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun v _ => once C.index v)

/-- Sum a local slot estimate against the actual catalog entry counts,
ordinary vertices, and compact edge tables. -/
theorem catalog_size (C : PhysicalBlock.Catalog B fallback) (s : Fin C.index.ids.length → Nat)
    (a b d : Nat) (localBound : ∀ i, let U := C.index.equiv i; let P := C.get U
      s i ≤ a*(graph P.graph P.caps).nE + b*U.val.card + d) :
    ∑ i,s i ≤ a*(4*B.G.nE)+b*B.G.nV+d*B.G.nV := by
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localBound i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at total
  have count : C.index.ids.length≤B.G.nV := by simpa using C.index.distinct.length_le_card
  rw [Nat.mul_comm d B.G.nV]
  exact total.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a (catalog_edges C))
    (Nat.mul_le_mul_left b (catalog_ordinary C))) (Nat.mul_le_mul_right d count))

/-- Even if the parent carries many unused terminals, each catalog vertex
uses at least one original edge incidence and each block has a vertex. -/
theorem catalog_ordinary_edges (C : PhysicalBlock.Catalog B fallback) (normal : UnitFour B.G B.c) :
    (∑ i : Fin C.index.ids.length,(C.index.equiv i).val.card) ≤ 2*B.G.nE := by
  let I := C.index
  have count (i : Fin I.ids.length) : (I.equiv i).val.card =
      ∑ v : Fin B.G.nV, if v∈(I.equiv i).val then 1 else 0 := by simp
  have per (v : Fin B.G.nV) : (∑ i : Fin I.ids.length, if v∈(I.equiv i).val then 1 else 0)≤degree B.G B.c v := by
    by_cases member : ∃ i : Fin I.ids.length,v∈(I.equiv i).val
    · obtain ⟨i,h⟩ := member
      have ord : Ordinary B.G v := by
        apply zeroComponent_ordinary B.G B.c (u:=(I.equiv i).minVertex)
        rw [(I.equiv i).minVertex_spec.2]
        exact h
      rw [normal.2 v ord]
      exact (once I v).trans (by decide)
    · push_neg at member
      simp [member]
  change (∑ i : Fin I.ids.length,(I.equiv i).val.card)≤_
  simp_rw [count]
  rw [Finset.sum_comm]
  have edgeSum := handshaking (G:=B.G) B.c
  simp only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at edgeSum
  exact (Finset.sum_le_sum (fun v _ => per v)).trans_eq edgeSum

theorem catalog_count_edges (C : PhysicalBlock.Catalog B fallback) (normal : UnitFour B.G B.c) :
    C.index.ids.length≤2*B.G.nE := by
  have nonempty (i : Fin C.index.ids.length) : 1≤(C.index.equiv i).val.card := by
    apply Finset.card_pos.mpr
    exact ⟨(C.index.equiv i).minVertex,(C.index.equiv i).minVertex_spec.2 ▸
      zeroComponent_self B.G B.c (C.index.equiv i).minVertex_spec.1⟩
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => nonempty i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at count
  exact count.trans (catalog_ordinary_edges C normal)

theorem catalog_size_edges (C : PhysicalBlock.Catalog B fallback) (normal : UnitFour B.G B.c)
    (s : Fin C.index.ids.length → Nat) (a b d : Nat)
    (localBound : ∀i,let U:=C.index.equiv i;let P:=C.get U
      s i≤a*(graph P.graph P.caps).nE+b*U.val.card+d) :
    ∑ i,s i ≤ a*(4*B.G.nE)+b*(2*B.G.nE)+d*(2*B.G.nE) := by
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localBound i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at total
  rw [Nat.mul_comm d (2*B.G.nE)]
  exact total.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a (catalog_edges C))
    (Nat.mul_le_mul_left b (catalog_ordinary_edges C normal))) (Nat.mul_le_mul_right d (catalog_count_edges C normal)))

/-- When local slot counts sum to S, all their unit-pairing scalar work
costs O(S^(7/2) log⁴ S) in total. The number of blocks incurs no extra factor. -/
theorem sum_scalar {r S : Nat} (s cost : Fin r → Nat) (pos : ∀i,0<s i) (total : ∑ i,s i≤S)
    (paid : ∀i,cost i≤(2+3*s i)*(PersistentCost.query (s i)*ForkPhaseSchedule.multiplier (s i))) :
    ∑ i,cost i ≤ 5*S*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) := by
  let q := PersistentCost.query S*ForkPhaseSchedule.multiplier S
  have per (i) : cost i ≤ 5*s i*q := by
    have le := (Finset.single_le_sum (f:=s) (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)).trans total
    exact (paid i).trans (Nat.mul_le_mul (by have := pos i;omega) (fee_mono le))
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  rw [←Finset.sum_mul,←Finset.mul_sum] at sum
  exact sum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ total))

end Multiflow.DoubleClique.Island.Frozen.CompactEdges
