import Multiflow.Center.Forks.DoubleCliqueNaturalForkTurnCycle
import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitCycle

/-! A natural-fork link obstruction has three unit restoring capacities.
A larger link would be traversed in opposite directions from the same
terminal on two of the four positive turns of an optimal stock. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit ExteriorPrice PriceFour.Mixed
open private cut_oriented from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourDestinations
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem through_paired (D : FourFork G c v) (a : Fin 3)
    {i j : Fin 4} {s t : Fin G.nV} {xs : PhysicalSteps G}
    (T : Through (P:=ports D) (s:=s) (t:=t) xs i j) :
    Nonempty (Through (P:=ports (D.permuted (pairing a))) (s:=s) (t:=t) xs (pairedPort a i) (pairedPort a j)) := by
  have decode : ∀ a : Fin 3, ∀ i : Fin 4, pairing a (slot (pairedPort a i)) = slot i := by decide +kernel
  have old (u : Fin 4) : ∃ b : Fin 4, slot b=pairing a (slot u) := slot_bijective.2 _
  have out (ys) (outside : Outside (ports D) ys) : Outside (ports (D.permuted (pairing a))) ys := by
    intro e he used
    obtain ⟨u,rfl⟩ := used
    obtain ⟨b,hb⟩ := old u
    exact outside _ he ⟨b,congrArg D.arm hb⟩
  refine ⟨T.head,T.tail,?_,?_,out _ T.leftOutside,out _ T.rightOutside,?_⟩
  · change G.WalksTo s T.head (D.neighbor (pairing a (slot (pairedPort a i))))
    rw [decode]; exact T.left
  · change G.WalksTo (D.neighbor (pairing a (slot (pairedPort a j)))) T.tail t
    rw [decode]; exact T.right
  · change _ = _ ++ [D.arm (pairing a (slot (pairedPort a i))), D.arm (pairing a (slot (pairedPort a j)))] ++ _
    rw [decode,decode]; exact T.list_eq

/-- Any occupied turn admits a single ordered terminal pair that is geodesic
through every link whose restoring capacity is attained by this stock. -/
theorem LinkObstruction.ordered_turn (B : LinkObstruction n m)
    (F : Stock B.graph) (opt : Optimal B.graph B.capacity F) (i j : Fin 4) (ne : i≠j)
    (flow : 0<mass F (ports B.fork) i j) :
    ∃ u v : Terminal n m, ∀ a : Fin 3,
      ((B.critical a).capacity : ℝ) = crossingLoad (B.fork.permuted (pairing a)) F →
      LinkInterval ((B.critical a).sites (pairSide a i)) ((B.critical a).sites (pairSide a j)) u v := by
  obtain ⟨z,mem,pos,hit,use⟩ := PriceFour.Mixed.positive_turn F (ports B.fork) i j opt.1.1 flow
  have tight := (le_antisymm (B.optimal.2 F opt.1) (opt.2 B.stock B.optimal.1)).trans B.tight
  have path (l r : Fin 4) (lr : l≠r)
      (T : Through (P:=ports B.fork) (s:=B.graph.terminal z.1.src) (t:=B.graph.terminal z.1.dst) z.1.steps l r)
      (a : Fin 3) (sharp : ((B.critical a).capacity : ℝ) = crossingLoad (B.fork.permuted (pairing a)) F) :
      LinkInterval ((B.critical a).sites (pairSide a l))
        ((B.critical a).sites (pairSide a r)) z.1.src z.1.dst := by
    have inj : ∀ a : Fin 3, Function.Injective (pairedPort a) := by unfold Function.Injective; decide +kernel
    exact (B.critical a).through_interval B.unit F opt.1 tight sharp z mem pos _ _ ((inj a).ne lr)
      (through_paired B.fork a T).some
  rcases cut_oriented B.fork B.unit z.1 i j ne hit use with ⟨T⟩|⟨T⟩
  · exact ⟨_,_,path i j ne T.some⟩
  · exact ⟨_,_,fun a sharp => (path j i ne.symm T.some a sharp).reverse⟩

/-- Each of the three physical pairings in a natural-root obstruction has
restoring capacity exactly one. -/
theorem LinkObstruction.all_unit (B : LinkObstruction n m) (k : Fin 3) : (B.critical k).capacity=1 := by
  rcases (B.critical k).cases with unit|two
  · exact unit
  exfalso
  obtain ⟨a,b,_,hu,_⟩ := B.unit_pair
  have diff : k≠a := fun e => by rw [e,hu] at two; contradiction
  obtain ⟨side,u,names⟩ := (B.critical a).named_unit_end hu
  have walk (h : Fin 2) : ∃ z : Terminal n m,
      LinkInterval ((B.critical k).sites h) ((B.critical k).sites (1-h)) u z := by
    obtain ⟨i,j,si,sj,ki,kj⟩ := (by decide +kernel :
      ∀ (k a : Fin 3), k≠a → ∀ (side h : Fin 2), ∃ i j : Fin 4,
        pairSide a i=side ∧ pairSide a j≠side ∧ pairSide k i=h ∧ pairSide k j=1-h) k a diff side h
    have apart : pairSide k i ≠ pairSide k j := by rw [ki,kj]; fin_cases h <;> decide
    have ne : i≠j := fun e => apart (congrArg _ e)
    have flow := B.turn_load_at_two k two B.stock B.optimal i j ne
    obtain ⟨x,z,interval⟩ := B.ordered_turn B.stock B.optimal i j ne (by rw [flow,if_neg apart]; norm_num)
    have sharp := (B.full_at_two k two B.stock B.optimal).1
    have ax := (names _ _ (fun e => sj (e.symm.trans si)) x z (interval a (sharp a))).1 si
    exact ⟨z,by simpa only [ki,kj,ax] using interval k (sharp k)⟩
  obtain ⟨p,hp⟩ := walk 0
  obtain ⟨q,hq⟩ := walk 1
  change LinkInterval ((B.critical k).sites 0) ((B.critical k).sites 1) u p at hp
  change LinkInterval ((B.critical k).sites 1) ((B.critical k).sites 0) u q at hq
  have eq := same_start_reversed_link hp hq
  exact (Nat.ne_of_gt (B.critical k).positive) ((siteDist_eq_zero _ _).mpr eq)

end Multiflow.DoubleClique.Island.NaturalFork
