import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorMidpointBypass

/-! A route through the four-port center pays three on each side of its visit.
The distinguished arm pays directly; at every other arm the three exterior
pins charge the terminal-to-port segment. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open CenterSplit
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem leg_lower (D : FourFork G c v) (f : Fin 3 → Pinned G)
    (col : ∀ (t : Terminal n m) (j : Fin 3),
      6 ≤ ∑ k : Fin 3, siteDist (natural t) ((f k).val (D.neighbor (SingleArm.port j))))
    (t : Terminal n m) (i : Fin 4) (cost : ℝ)
    (walk : (∑ k : Fin 3, (siteDist (natural t) ((f k).val ((ports D).neighbor i)) : ℝ)) ≤ 2*cost) :
    3 ≤ cost + midpointBill D f ((ports D).edge i) := by
  by_cases distinguished : i = 0
  · subst i
    have nn : (0 : ℝ) ≤ ∑ k : Fin 3, (siteDist (natural t) ((f k).val ((ports D).neighbor 0)) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    change 3 ≤ cost + midpointBill D f (D.arm (0,false))
    simp only [midpointBill,D.mem_armSet,if_true]
    linarith only [walk,nn]
  · have tags : ∀ i : Fin 4, i ≠ 0 → ∃ j : Fin 3, slot i = SingleArm.port j := by decide +kernel
    obtain ⟨j,eq⟩ := tags i distinguished
    have lower : (6 : ℝ) ≤ ∑ k : Fin 3, (siteDist (natural t) ((f k).val (D.neighbor (SingleArm.port j))) : ℝ) := by
      exact_mod_cast col t j
    change (∑ k : Fin 3, (siteDist (natural t) ((f k).val (D.neighbor (slot i))) : ℝ)) ≤ 2*cost at walk
    rw [eq] at walk
    have fee : 0 ≤ midpointBill D f (D.arm (slot i)) := by
      simp only [midpointBill,D.mem_armSet,if_true]
      split <;> norm_num
    change 3 ≤ cost + midpointBill D f (D.arm (slot i))
    linarith only [walk,lower,fee]

/-- Charging three on the distinguished arm and summing the exterior lengths
of three pinned labelings pays for three copies of every terminal route. -/
theorem midpointBill_route (D : FourFork G c v) (one : ∀ e, c e = 1)
    (f : Fin 3 → Pinned G)
    (col : ∀ (t : Terminal n m) (j : Fin 3),
      6 ≤ ∑ k : Fin 3, siteDist (natural t) ((f k).val (D.neighbor (SingleArm.port j))))
    (p : Route G) : 3 * (dist p.src p.dst : ℝ) ≤ pathLength (midpointBill D f) p := by
  have outside {u w : Fin G.nV} (xs : PhysicalSteps G) (walk : G.WalksTo u xs w)
      (off : Outside (ports D) xs) :=
    midpointBill_walk_lower D f xs walk (fun z hz h =>
      off z.1 (List.mem_map_of_mem hz) ((range_ports D z.1).mpr h))
  have pinned (k : Fin 3) (t : Terminal n m) : (f k).val (G.terminal t) = natural t := (f k).property t
  rw [pathLength_eq_steps]
  rcases decompose (ports D) (covers_ports D one) p.steps p.walksTo p.simple
    (D.ordinary _).symm (D.ordinary _).symm with off | ⟨i,j,_,⟨T⟩⟩
  · have h := outside p.steps p.walksTo off
    simp only [pinned,natural_distance,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith only [h]
  · have left := outside T.head T.left T.leftOutside
    have right := outside T.tail T.right T.rightOutside
    simp only [pinned] at left right
    simp only [siteDist_symm ((f _).val ((ports D).neighbor j))] at right
    have a := leg_lower D f col p.src i _ left
    have b := leg_lower D f col p.dst j _ right
    have eq := congrArg (fun es => (es.map (midpointBill D f)).sum) T.list_eq
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,add_zero,List.map_map,Function.comp_def] at eq
    have ub : dist p.src p.dst ≤ 2 := by
      rcases p.src with a|a <;> rcases p.dst with b|b <;> simp [dist] <;> split <;> decide
    have bound : (dist p.src p.dst : ℝ) ≤ 2 := by exact_mod_cast ub
    linarith only [a,b,eq,bound]

end Multiflow.DoubleClique.Island.ExteriorPrice
