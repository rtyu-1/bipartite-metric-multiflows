import Multiflow.Center.Matchings.DoubleCliqueCenterProgressMatching
import Multiflow.Center.Configuration.DoubleCliqueArmedShaving

/-! An optimal stock supported on only one pair at a four-port site
survives the complete split that couples this pair. The proof uses the
split-dual price identity and never needs to erase loops in a new route. -/
namespace Karzanov.DoubleClique.Island.CenterProgress
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

theorem two_unused_split_price (D : FourFork G c v) (F : Stock G) (valid : Feasible G c F)
    (unused : ∀ b : Bool, load F (D.arm (1,b)) = 0) (g : Pinned D.network) :
    value F ≤ pinnedCost D.capacity g := by
  classical
  let S : Finset FourPorts := {(1,false),(1,true)}
  let cap := D.shavedArmCapacity S 1
  have fits (e : Fin G.nE) : load F e ≤ cap e := by
    unfold cap FourFork.shavedArmCapacity
    split
    next mem =>
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp mem
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [unused]; norm_num
      · rw [Finset.mem_singleton.mp hi,unused]; norm_num
    next => exact valid.2 e
  let L := D.asRows.portLabel g
  let x := L (0,false)
  let f := D.asRows.replacement g x
  have bound := realWeakDuality (lengthOf f.val) (pinned_admissible f.val f.property) F valid.1 cap fits
  rw [D.partial_price S 1 f,one_mul] at bound
  have charge (i : FourPorts) : lengthOf f.val (D.arm i) = (siteDist x (L i) : ℝ)/2 := by
    rw [D.length_arm, D.asRows.replacement_at]
    have label : f.val (D.neighbor i) = L i := D.asRows.replacement_off g x _ (D.away i)
    rw [label]
  have sum := D.asRows.price_replacement g x
  change 2 * pinnedCost c f + _ = _ at sum
  simp only [ForkRows.chordCharge,ForkRows.starCharge,Fin.sum_univ_two,Fintype.sum_prod_type,
    Fintype.sum_bool,Nat.cast_add] at sum
  change 2*pinnedCost c f + ((siteDist _ _ : ℝ) + (siteDist _ _ : ℝ)) = _ at sum
  have self : siteDist x x=0 := by cases x <;> simp [siteDist,leftPrice,rightPrice]
  change 2*pinnedCost c f + ((siteDist x (L (0,true)) : ℝ) + (siteDist (L (1,false)) (L (1,true)) : ℝ)) =
    2*pinnedCost D.capacity g + (((siteDist x (L (0,true)) : ℝ) + (siteDist x x : ℝ)) +
      ((siteDist x (L (1,true)) : ℝ) + (siteDist x (L (1,false)) : ℝ))) at sum
  simp only [self,Nat.cast_zero,add_zero] at sum
  simp [FourFork.selectedScore,S,charge] at bound
  linarith [show (0 : ℝ) ≤ (siteDist (L (1,false)) (L (1,true)) : ℝ) by positivity]

theorem Input.not_two_unused (B : Input n m) {v} (D : FourFork B.G B.c v)
    (dual : PinnedDuality D.network) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (top : value F = terminalCeiling B.G B.c) (unused : ∀ b : Bool, load F (D.arm (1,b)) = 0) : False := by
  obtain ⟨_,g,Q,_,opt,_,price,_⟩ := B.split_certificate D dual
  have survives := two_unused_split_price D F valid unused g
  rw [← price,top] at survives
  exact (not_lt_of_ge survives) (B.strict D Q opt)

end
end Karzanov.DoubleClique.Island.CenterProgress
