import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmSpectrum
import Multiflow.Center.TerminalArms.DoubleCliqueActiveDoubleArmPin

/-! Removing two adjacent four-arm stars, edge by edge.  Shared neighbors
outside the two stars may occur more than once among the outer incidences. -/
namespace Multiflow.DoubleClique.DoubleStarWitness
open Island Island.ExteriorPrice
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}
variable {D : FourFork G c v} {E : FourFork G c w} {i j : FourPorts}

structure Shared (D : FourFork G c v) (E : FourFork G c w) (i j : FourPorts) : Prop where
  across : D.neighbor i=w
  back : E.neighbor j=v
  same : D.arm i=E.arm j
  unique : ∀ u t, D.arm u=E.arm t → u=i ∧ t=j

theorem Shared.symm (S : Shared D E i j) : Shared E D j i :=
  ⟨S.back,S.across,S.same.symm,fun u t eq => (S.unique t u eq.symm).symm⟩

theorem Shared.of_injective (inj : Function.Injective D.neighbor) (across : D.neighbor i=w)
    (same : D.arm i=E.arm j) : Shared D E i j := by
  have diff : v≠w := fun eq => D.away i (across.trans eq.symm)
  have ends (u t) (eq : D.arm u=E.arm t) : D.neighbor u=w ∧ E.neighbor t=v := by
    have h := D.joined u
    rw [eq] at h
    rcases h with h|h <;> rcases E.joined t with k|k <;>
      have l := Prod.mk.inj (h.symm.trans k) <;> tauto
  refine ⟨across,(ends i j same).2,same,?_⟩
  intro u t eq
  have ui := inj ((ends u t eq).1.trans across.symm)
  subst u
  exact ⟨rfl,E.arm.injective (eq.symm.trans same)⟩

private theorem in_both (S : Shared D E i j) (t : FourPorts) :
    E.arm t ∈ D.armSet ↔ t=j := by
  constructor
  · intro h
    obtain ⟨u,_,eq⟩ := Finset.mem_map.mp h
    exact (S.unique u t eq).2
  · rintro rfl
    rw [← S.same]
    exact D.mem_armSet i

/-- Doubled contribution of the edges outside both physical four-arm stars. -/
noncomputable def outside (D : FourFork G c v) (E : FourFork G c w) (f : Pinned G) : ℝ :=
  ∑ e, if e ∈ D.armSet ∨ e ∈ E.armSet then 0 else 2*lengthOf f.val e*c e

private theorem outside_symm (f : Pinned G) : outside D E f = outside E D f := by
  simp only [outside,or_comm]

theorem exterior_eq (S : Shared D E i j) (f : Pinned G) :
    2 * D.exteriorScore f = outside D E f +
      ∑ t, if t=j then 0 else (siteDist (f.val w) (f.val (E.neighbor t)) : ℝ) := by
  let fee (e : Fin G.nE) := 2*lengthOf f.val e*c e
  have lhs : 2*D.exteriorScore f = ∑ e, if e ∈ D.armSet then 0 else fee e := by
    rw [FourFork.exteriorScore,Finset.mul_sum]
    have diff : Finset.univ \ D.armSet = Finset.univ.filter (fun e => e ∉ D.armSet) := by ext; simp
    rw [diff,Finset.sum_filter]
    simp only [ite_not,fee,mul_assoc]
  have residual : (∑ e ∈ E.armSet, if e ∈ D.armSet then 0 else fee e) =
      ∑ t, if t=j then 0 else (siteDist (f.val w) (f.val (E.neighbor t)) : ℝ) := by
    rw [FourFork.armSet,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro t _
    change (if E.arm t ∈ D.armSet then 0 else fee (E.arm t))=_
    simp only [in_both S t]
    by_cases h : t=j
    · simp only [if_pos h]
    · simp only [if_neg h,fee,E.length_arm,E.live,Nat.cast_one,mul_one]
      ring
  rw [lhs,← residual]
  have asFilter : E.armSet = Finset.univ.filter (fun e => e ∈ E.armSet) := by ext; simp
  unfold outside
  conv_rhs => rhs; rw [asFilter,Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e∈D.armSet <;> by_cases k : e∈E.armSet <;> simp [h,k,fee]

end Multiflow.DoubleClique.DoubleStarWitness
