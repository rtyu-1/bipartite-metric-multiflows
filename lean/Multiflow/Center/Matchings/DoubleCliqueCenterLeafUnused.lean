import Multiflow.Center.Matchings.DoubleCliqueCenterLeafShore

/-! Every simple route traversing the pendant bridge has opposite-color
ends. Consequently no optimal stock uses the bridge. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CenterSplit
open private distance_class from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafColor
variable {n m : ℕ} {G : Network n m}

private theorem first_edge {s t} (xs : PhysicalSteps G) (walk : G.WalksTo s xs t) (ne : s ≠ t) :
    ∃ e x, e ∈ xs.map Prod.fst ∧ G.Joins e x s := by
  cases xs with
  | nil => exact (ne walk).elim
  | cons z xs => exact ⟨z.1,z.2,List.mem_cons_self,walk.1.symm⟩

private theorem last_edge {s t} (xs : PhysicalSteps G) (walk : G.WalksTo s xs t) (ne : s ≠ t) :
    ∃ e x, e ∈ xs.map Prod.fst ∧ G.Joins e x t := by
  induction xs generalizing s with
  | nil => exact (ne walk).elim
  | cons z xs ih =>
    by_cases eq : z.2=t
    · exact ⟨z.1,s,List.mem_cons_self,eq ▸ walk.1⟩
    · obtain ⟨e,x,he,join⟩ := ih walk.2 eq
      exact ⟨e,x,List.mem_cons_of_mem _ he,join⟩

theorem UniqueCenterFailure.pendant_crossing_color (B : UniqueCenterFailure n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) (p : Route B.G)
    (hit : p.uses (D.arm (1,true)) = true) : terminalBlue p.src ≠ terminalBlue p.dst := by
  classical
  intro same
  let P := ports D
  have used : P.edge 3 ∈ p.steps.map Prod.fst := List.contains_iff_mem.mp hit
  have inside : ∀ k : Fin 4, k ≠ 3 → ∃ z, P.neighbor k=B.G.terminal z ∧ terminalBlue z=terminalBlue s := by
    intro k nk
    have pair {i j : FourPorts} {l r : Terminal n m} (ne : i ≠ j)
        (a : D.neighbor i = B.G.terminal l) (b : D.neighbor j = B.G.terminal r) :
        terminalBlue l=terminalBlue r :=
      ((distance_class l r).mp (B.distinct_same_color_arms dual D.ordinary (D.arm i) (D.arm j)
        (fun eq => ne (D.arm.injective eq)) l r (a ▸ D.joined i) (b ▸ D.joined j))).2
    fin_cases k
    · exact ⟨s,hs,rfl⟩
    · exact ⟨t,ht,pair (i := (0,true)) (j := (0,false)) (by decide) ht hs⟩
    · exact ⟨u,hu,pair (i := (1,false)) (j := (0,false)) (by decide) hu hs⟩
    · exact (nk rfl).elim
  have outer {e x r} (out : e ∉ Set.range P.edge) (arm : B.G.Joins e x (B.G.terminal r)) :
      terminalBlue r ≠ terminalBlue s := by
    have xo : CutParity.Ordinary B.G x := by
      intro z eq
      have zero := B.noDirect e z r (eq ▸ arm)
      rw [B.one] at zero
      contradiction
    have xv : x ≠ v := by
      intro eq
      subst x
      exact out (covers_ports D B.one _ _ arm)
    exact B.pendant_exterior_color D dual s t u hs ht hu ord x xo xv e r arm
  rcases decompose P (covers_ports D B.one) p.steps p.walksTo p.simple
        (D.ordinary _).symm (D.ordinary _).symm with out|⟨i,j,ne,⟨z⟩⟩
  · exact out (P.edge 3) used ⟨3,rfl⟩
  have bridge : i=3 ∨ j=3 := by
    rw [z.list_eq] at used
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
    have nohead := fun h => z.leftOutside (P.edge 3) h ⟨3,rfl⟩
    have notail := fun h => z.rightOutside (P.edge 3) h ⟨3,rfl⟩
    have inject : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
    rcases used with (before|mid)|after
    · exact (nohead before).elim
    · exact mid.imp (fun h => (inject h).symm) (fun h => (inject h).symm)
    · exact (notail after).elim
  have inner (k : Fin 4) (nk : k ≠ 3) (mem : P.edge k ∈ p.steps.map Prod.fst) :
      terminalBlue p.src=terminalBlue s ∧ terminalBlue p.dst=terminalBlue s := by
    obtain ⟨r,hr,cr⟩ := inside k nk
    have join := P.joins k
    rw [hr] at join
    rcases end_of_used_arm p join (List.contains_iff_mem.mpr mem) with a|a
    · rw [a] at cr
      exact ⟨cr,same.symm.trans cr⟩
    · rw [a] at cr
      exact ⟨same.trans cr,cr⟩
  rcases bridge with rfl|rfl
  · have far := inner j ne.symm (by rw [z.list_eq]; simp)
    have away : B.G.terminal p.src ≠ P.neighbor 3 := (ord _).symm
    obtain ⟨e,x,member,arm⟩ := first_edge z.head z.left away
    exact outer (z.leftOutside e member) arm far.1
  · have far := inner i ne (by rw [z.list_eq]; simp)
    have away : P.neighbor 3 ≠ B.G.terminal p.dst := ord _
    obtain ⟨e,x,member,arm⟩ := last_edge z.tail z.right away
    exact outer (z.rightOutside e member) arm far.2

theorem UniqueCenterFailure.pendant_unused (B : UniqueCenterFailure n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) (F : Stock B.G)
    (opt : Optimal B.G B.c F) : load F (D.arm (1,true)) = 0 := by
  classical
  obtain ⟨J,hj,sj⟩ := B.saturated
  have sat := (ceiling_iff_saturated opt.1).mp
    ((value_le_ceiling opt.1).antisymm (((ceiling_iff_saturated hj).mpr sj).symm.le.trans (opt.2 J hj)))
  unfold load
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  split
  next used =>
    by_contra nonzero
    have pos := lt_of_le_of_ne (opt.1.1 a ha) (fun eq => nonzero eq.symm)
    exact B.pendant_crossing_color D dual s t u hs ht hu ord a.1 used
      (((distance_class _ _).mp (sat.2 a ha pos)).2)
  next => rfl

end
end Multiflow.DoubleClique.Island
