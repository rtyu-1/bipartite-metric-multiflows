import Multiflow.Center.AdjacentVertices.DoubleStarPatternsOrbit

/-! Exhaustiveness of the 366 adjacent-star representatives. The output of
each theorem contains the two incidence swaps and a color-preserving injection
back into the named terminals of the original graph, for arbitrary arities. -/
namespace Multiflow.DoubleClique.DoubleStarPatterns

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem aaaTwo : checkGrow 2 0 3 (good [1,2,2,2])=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem aaaOne : checkGrow 2 0 4 (good [1,2,2,2])=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem aabLastTwo : checkGrow 2 1 3 (good [1,2,2,-1])=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem aabLastOne : checkGrow 2 1 4 (good [1,2,2,-1])=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem aabMiddleTwo : checkGrow 2 1 3 (good [1,2,-1,2])=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem aabMiddleOne : checkGrow 2 1 4 (good [1,2,-1,2])=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem abbTwo : checkGrow 2 2 3 (good [1,2,-1,-2])=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem abbOne : checkGrow 2 2 4 (good [1,2,-1,-2])=true := by decide +kernel

private theorem complete_cells : CompleteCells := by
  intro l hl d hd
  simp only [headers,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · rcases hd with rfl|rfl
    · exact aaaTwo
    · exact aaaOne
  · rcases hd with rfl|rfl
    · exact aabLastTwo
    · exact aabLastOne
  · rcases hd with rfl|rfl
    · exact aabMiddleTwo
    · exact aabMiddleOne
  · rcases hd with rfl|rfl
    · exact abbTwo
    · exact abbOne

variable {n m : ℕ}

/-- One arm at each endpoint of the shared edge. -/
theorem cover_one {r : Terminal n m} (u : Fin 3→Terminal n m)
    (hu : NaturalArmPattern r u) (shared : dist r (u 0)=2) {s : Terminal n m}
    (v : Fin 3→Terminal n m) (hv : NaturalArmPattern s v) :
    ∃ (l h : Bool) (k : List Int), k∈representatives ∧
      Represents r (orderOne r (u 0) (u 1) (u 2) l ++ orderOne s (v 0) (v 1) (v 2) h) k :=
  one_from_cells complete_cells u hu shared v hv

/-- The opposite endpoint has two terminal arms and a third, distinct root
of their common color as its witness. -/
theorem cover_two {r : Terminal n m} (u : Fin 3→Terminal n m)
    (hu : NaturalArmPattern r u) (shared : dist r (u 0)=2) (a b z : Terminal n m)
    (ab : a≠b) (az : a≠z) (bz : b≠z) (ca : a.isLeft=b.isLeft) (cz : a.isLeft=z.isLeft) :
    ∃ (l h : Bool) (k : List Int), k∈representatives ∧
      Represents r (orderOne r (u 0) (u 1) (u 2) l ++ orderTwo a b z h) k :=
  two_from_cells complete_cells u hu shared a b z ab az bz ca cz

end Multiflow.DoubleClique.DoubleStarPatterns
