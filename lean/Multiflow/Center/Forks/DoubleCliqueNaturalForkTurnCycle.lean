import Multiflow.Center.Forks.DoubleCliqueNaturalForkSpectrum
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourDestinations

/-! The six individual turn loads at a natural four-fork with a restoring
capacity of two. Each pair in the exceptional matching has zero mass and
each of the four transverse pairs has mass one half. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit ExteriorPrice PriceFour.Mixed
open private real_shape measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def portId (j : FourPorts) : Fin 4 :=
  if j.1=0 then (if j.2 then 1 else 0) else (if j.2 then 3 else 2)

/-- Index of an original port in the star reordered by the specified pairing. -/
def pairedPort (a : Fin 3) (i : Fin 4) : Fin 4 := portId ((pairing a).symm (slot i))

/-- Side of a physical port in one of the three possible partitions into pairs. -/
def pairSide (a : Fin 3) (i : Fin 4) : Fin 2 := (slot (pairedPort a i)).1

private def crossCount (a : Fin 3) (x : Mask) : ℕ :=
  let t (j : FourPorts) := x (portId (pairing a j))
  if (t (0,false) || t (0,true)) && (t (1,false) || t (1,true)) then 1 else 0

private theorem pair_count : ∀ (a : Fin 3) (i j : Fin 4), i≠j → pairSide a i = pairSide a j →
    ∀ x : Mask, shape x →
    2*(if x i && x j then 1 else 0) + crossCount a x =
      (if x i then 1 else 0) + (if x j then 1 else 0) := by
  unfold shape
  decide +kernel

/-- The two loads on one side of a pairing pay once for every transverse
turn and twice for every turn inside that side. -/
theorem two_mass_add_crossing (D : FourFork G c v) (one : ∀ e, c e=1) (F : Stock G)
    (a : Fin 3) (i j : Fin 4) (ne : i≠j) (same : pairSide a i=pairSide a j) :
    mass F (ports D) i j + mass F (ports D) i j + crossingLoad (D.permuted (pairing a)) F =
      load F ((ports D).edge i) + load F ((ports D).edge j) := by
  have row (p : Route G) : double (mark (ports D) p) i j + double (mark (ports D) p) i j +
      crossingFlag (D.permuted (pairing a)) p = single (mark (ports D) p) i + single (mark (ports D) p) j := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (pair_count a i j ne same _ (real_shape D one p))
    have decoded (b : FourPorts) : slot (portId b)=b := (by decide +kernel : ∀ b : FourPorts, slot (portId b)=b) b
    simpa only [crossCount,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
      two_mul,double,single,mark,ports,decoded,crossingFlag] using h
  have h := congrArg (bill F) (funext row)
  simpa only [bill_add,measure_port,mass,crossingLoad] using h

/-- The four transverse turns all have mass one half. The other two turns
are absent from every optimal stock. -/
theorem LinkObstruction.turn_load_at_two (B : LinkObstruction n m) (k : Fin 3)
    (two : (B.critical k).capacity=2) (F : Stock B.graph) (opt : Optimal B.graph B.capacity F)
    (i j : Fin 4) (ne : i≠j) :
    mass F (ports B.fork) i j = if pairSide k i=pairSide k j then 0 else 1/2 := by
  obtain ⟨a,same,unique⟩ := (by unfold ExistsUnique; decide +kernel : ∀ i j : Fin 4, i≠j → ∃! a : Fin 3,
    pairSide a i=pairSide a j) i j ne
  obtain ⟨sharp,full⟩ := B.full_at_two k two F opt
  have count := two_mass_add_crossing B.fork B.unit F a i j ne same
  rw [← sharp,full,full] at count
  by_cases eq : pairSide k i=pairSide k j
  · rw [if_pos eq]
    rw [← unique k eq,two] at count
    norm_num at count ⊢
    linarith
  · rw [if_neg eq]
    have other : a≠k := fun e => eq (e ▸ same)
    obtain ⟨b,h,ne,ub,uh⟩ := B.unit_pair
    have left : k≠b := fun e => by rw [e,ub] at two; contradiction
    have right : k≠h := fun e => by rw [e,uh] at two; contradiction
    have which : a=b ∨ a=h := by omega
    have unit : (B.critical a).capacity=1 := which.elim (fun e => e ▸ ub) (fun e => e ▸ uh)
    rw [unit] at count
    norm_num at count ⊢
    linarith

end Multiflow.DoubleClique.Island.NaturalFork
