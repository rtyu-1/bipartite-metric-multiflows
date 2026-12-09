import Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreFrozen

/-! A loop or suppressed pair consumes positive physical capacity. Its
single chord cannot introduce new ordinary-to-ordinary mass. -/
namespace Multiflow.DoubleClique.Island.CleanupMass
open ForkTagPotential
open private ordinary from Multiflow.Complexity.Recursion.DoubleCliqueForkTagPotential
open private endpoint₁ endpoint₂ from Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreFrozen
open private strip_eq from Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV}

private def tipCount (P : ForkRows 1 G c v) : ℕ :=
  ∑ j : Fin 1, if ordinary G (P.neighbor (j,false)) || ordinary G (P.neighbor (j,true)) then 1 else 0

private theorem pair_mass (P : ForkRows 1 G c v) :
    mass (PairRowsRead.graph P) (PairRowsRead.cap P)+tipCount P=mass G c := by
  let flag (e : Fin G.nE) := ordinary G (G.edge e).1 && ordinary G (G.edge e).2
  let q (e : Fin G.nE) : ℕ := if flag e then 1 else 0
  have total : mass G c=∑ e,c e*q e := by simp [mass,q,flag,mul_ite]
  rw [total,←P.sum_partition q]
  change (∑ j : Fin (G.nE+1), if ordinary (PairRowsRead.graph P) ((PairRowsRead.graph P).edge j).1 &&
      ordinary (PairRowsRead.graph P) ((PairRowsRead.graph P).edge j).2 then PairRowsRead.cap P j else 0)+_=_
  rw [Fin.sum_univ_add,Nat.add_assoc]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro e _
    simp only [PairRowsRead.cap,PairRowsRead.graph,Fin.addCases_left]
    change (if flag e then (if ForkRows.kept (v:=v) e then c e else 0) else 0)=
        (if ForkRows.kept (v:=v) e then c e*q e else 0)
    by_cases live : ForkRows.kept (v:=v) e <;> cases h : flag e <;> simp [q,live,h]
  · have arm (i) : q (P.arm i) = if ordinary G (P.neighbor i) then 1 else 0 := by
      have ord : ordinary G v=true := decide_eq_true P.ordinary
      rcases P.joined i with h|h <;> simp [q,flag,h,ord]
    change (_:ℕ)+_=∑ i,q (P.arm i)
    simp_rw [arm]
    rw [Fintype.sum_prod_type]
    unfold tipCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp only [PairRowsRead.graph,PairRowsRead.cap,Fin.addCases_right]
    change (if (ordinary G (P.neighbor (j,false)) && ordinary G (P.neighbor (j,true))) then 1 else 0)+
      (if (ordinary G (P.neighbor (j,false)) || ordinary G (P.neighbor (j,true))) then 1 else 0)=_
    cases ordinary G (P.neighbor (j,false)) <;> cases ordinary G (P.neighbor (j,true)) <;> decide


theorem pair_le (P : ForkRows 1 G c v) : mass (PairRowsRead.graph P) (PairRowsRead.cap P)≤mass G c :=
  (Nat.le_add_right _ _).trans_eq (pair_mass P)

theorem strip_mass : mass G (TwoArmSmooth.strip G c)≤mass G c := by
  unfold mass
  apply Finset.sum_le_sum
  intro i _
  split <;> first | exact TwoArmSmooth.strip_le _ | exact le_rfl

theorem compact_mass (T : LiveCore.View G c) : mass T.graph T.capacity=mass G c := by
  classical
  rw [mass_eq,mass_eq]
  let f := fun e : Fin G.nE => if IsOrdinaryEdge G e then c e else 0
  apply (Finset.sum_congr rfl (g:=fun j => f (T.edge j)) ?_).trans (T.sum_live f (by intro e h; simp [f,h]))
  intro i _
  have ord : IsOrdinaryEdge T.graph i ↔ IsOrdinaryEdge G (T.edge i) := by
    rw [IsOrdinaryEdge,IsOrdinaryEdge,←endpoint₁,←endpoint₂]
    exact and_congr (T.ordinary _) (T.ordinary _)
  simp only [f,ord,LiveCore.View.capacity]

def Exceptional (G : Network n m) (c : Fin G.nE→ℕ) :=
  (∃ e,0<c e ∧ (G.edge e).1=(G.edge e).2) ∨ ∃ v,CutParity.Ordinary G v ∧ degree G c v=2

theorem strip_strict_of_stop (t : Terminal n m) (u : ∀ e,c e≤1)
    (miss : TwoArmSmooth.find t (fun i => (TwoArmSmooth.strip_le i).trans (u i)) TwoArmSmooth.strip_loopless=none)
    (bad : Exceptional G c) : (∑ i,TwoArmSmooth.strip G c i)<∑ i,c i := by
  by_cases loops : ∃ e,0<c e ∧ (G.edge e).1=(G.edge e).2
  · obtain ⟨j,p,eq⟩ := loops
    exact Finset.sum_lt_sum (fun i _ => TwoArmSmooth.strip_le i) ⟨j,Finset.mem_univ _,by rwa [strip_eq,if_pos eq]⟩
  · have eq : TwoArmSmooth.strip G c=c := by
      funext e
      rw [strip_eq]
      split
      · next h => exact (Nat.eq_zero_of_not_pos (fun p => loops ⟨_,p,h⟩)).symm
      · rfl
    obtain ⟨x,ord,two⟩ := bad.resolve_left loops
    have impossible := TwoArmSmooth.find_stop _ _ _ miss x ord
    exact (impossible (eq.symm ▸ two)).elim

end Multiflow.DoubleClique.Island.CleanupMass
