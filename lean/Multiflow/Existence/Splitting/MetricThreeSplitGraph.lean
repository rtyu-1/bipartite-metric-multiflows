import Multiflow.Existence.Splitting.MetricThreeSplitDistances
import Multiflow.Existence.Splitting.MetricThreeSplitInvoice

/-! The three complete splits of a four-arm star in a physical network.
The deactivated spokes keep their IDs and receive zero capacity. -/
namespace Multiflow.MetricThreeSplit
open DoubleClique DoubleClique.HiraiPaths DoubleClique.Island
open CenterSplit (Ports)
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m}

def chords : Fin 3 → Fin 2 → Fin 4 × Fin 4
  | 0, 0 => (0,1)
  | 0, 1 => (2,3)
  | 1, 0 => (0,2)
  | 1, 1 => (1,3)
  | 2, 0 => (0,3)
  | 2, 1 => (1,2)

def child (P : Ports G) (k : Fin 3) : Network n m where
  nV := G.nV
  nE := G.nE+2
  edge := Fin.addCases G.edge (fun s => (P.neighbor (chords k s).1,P.neighbor (chords k s).2))
  terminal := G.terminal
  terminal_injective := G.terminal_injective

def capacity (P : Ports G) (k : Fin 3) (C : Fin G.nE → ℝ) (b : ℝ) : Fin (child P k).nE → ℝ :=
  Fin.addCases (fun e => if e ∈ Set.range P.edge then 0 else C e) (fun _ => b)

theorem capacity_nonneg (P : Ports G) (k : Fin 3) (C : Fin G.nE → ℝ) (b : ℝ)
    (C0 : ∀ e, 0 ≤ C e) (b0 : 0 ≤ b) : ∀ e, 0 ≤ capacity P k C b e := by
  intro e
  refine Fin.addCases (fun e => ?_) (fun s => ?_) e
  · simp only [capacity,Fin.addCases_left]
    split <;> first | exact le_rfl | exact C0 _
  · simpa only [capacity,Fin.addCases_right] using b0

private def paired (k : Fin 3) (s : Fin 2) (i j : Fin 4) : Prop :=
  chords k s = (i,j) ∨ chords k s = (j,i)

private def linkPrice (k : Fin 3) (l : Fin (G.nE+2) → ℝ) (i j : Fin 4) :=
  if paired k 0 i j then l ((0:Fin 2).natAdd G.nE)
  else if paired k 1 i j then l ((1:Fin 2).natAdd G.nE) else 1

private theorem charged (k : Fin 3) (s : Fin 2) (l : Fin (G.nE+2) → ℝ) :
    linkPrice (G:=G) k l (chords k s).1 (chords k s).2 = l (s.natAdd G.nE) := by
  fin_cases k <;> fin_cases s <;> simp +decide [linkPrice,paired,chords]

/-- A physical dual solution for a split child supplies the exterior
certificate and charges exactly its two shortcut edges. -/
theorem quote_child (P : Ports G) (k : Fin 3) (R : Reward (Terminal n m))
    {l : Fin (child P k).nE → ℝ} (legal : PriceFeasible R.pay (child P k) l) :
    ∃ q : Quote P R,
      (∀ e, q.old e = l (e.castAdd 2)) ∧
      ∀ s, q.prices.link (chords k s).1 (chords k s).2 = l (s.natAdd G.nE) := by
  obtain ⟨d,nn,_,base,pin,lip,same,cross⟩ := exists_terminal_distances R legal
  have chord_cross (s : Fin 2) (i j : Fin 4) (match' : paired k s i j) (x y : Terminal n m) :
      R.pay x y ≤ d x (P.neighbor i) + d y (P.neighbor j) + l (s.natAdd G.nE) := by
    have direct (u v : Terminal n m) := cross u v (s.natAdd G.nE)
    simp only [child,Fin.addCases_right] at direct
    rcases match' with fwd | rev
    · have h := direct x y
      rw [fwd] at h
      linarith only [h]
    · have h := direct y x
      rw [rev,R.symm y x] at h
      linarith only [h]
  let f : ArmPrices R := {
    arm := fun i x => d x (P.neighbor i)
    link := linkPrice (G:=G) k l
    nonneg := fun _ _ => nn _ _
    linkNonneg := fun i j => by unfold linkPrice; split <;> first | exact legal.1 _ | (split <;> first | exact legal.1 _ | exact zero_le_one)
    symm := fun i j => by
      have comm (s : Fin 2) : paired k s i j ↔ paired k s j i := or_comm
      simp only [linkPrice,comm]
    same := fun i x y => same x y (P.neighbor i)
    via := fun i j x y => by
      unfold linkPrice
      split
      · exact chord_cross 0 i j ‹_› x y
      · split
        · exact chord_cross 1 i j ‹_› x y
        · linarith only [R.bounded x y,nn x (P.neighbor i),nn y (P.neighbor j)] }
  refine ⟨⟨f,fun e => l (e.castAdd 2),fun _ => legal.1 _,d,fun _ _ => rfl,base,pin,?_⟩,
    fun _ => rfl,fun s => charged (G:=G) k s l⟩
  intro i e u v inc
  have h := abs_le.mp (lip i (e.castAdd 2))
  simp only [child,Fin.addCases_left] at h
  rcases inc with fwd | rev
  · rw [fwd] at h
    linarith only [h.1]
  · rw [rev] at h
    exact h.2

theorem child_cost (P : Ports G) (k : Fin 3) (R : Reward (Terminal n m)) (C : Fin G.nE → ℝ) (b : ℝ)
    (q : Quote P R) (l : Fin (child P k).nE → ℝ)
    (old : ∀ e, q.old e = l (e.castAdd 2))
    (links : ∀ s, q.prices.link (chords k s).1 (chords k s).2 = l (s.natAdd G.nE)) :
    ∑ e, l e * capacity P k C b e =
      (∑ e, toll P q.old e * C e) +
      (q.prices.link (chords k 0).1 (chords k 0).2 + q.prices.link (chords k 1).1 (chords k 1).2) * b := by
  change (∑ e : Fin (G.nE+2), _) = _
  rw [Fin.sum_univ_add]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases live : e ∈ Set.range P.edge
    · simp only [capacity,Fin.addCases_left,toll,old,if_pos live,mul_zero,zero_mul]
    · simp only [capacity,Fin.addCases_left,toll,old,if_neg live]
  · rw [Fin.sum_univ_two]
    simp only [capacity,Fin.addCases_right,links,add_mul]

end
end Multiflow.MetricThreeSplit
