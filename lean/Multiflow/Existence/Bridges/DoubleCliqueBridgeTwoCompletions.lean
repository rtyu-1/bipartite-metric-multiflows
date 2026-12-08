import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeFreeTargets
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreData

/-! Choose the second tag root after observing the actual two tails of
the first completion. This permits every cross-bank pairing of halves. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open BridgeSew
variable {n m : ℕ} (B : UniqueCenterFailure n m)

/-- If a free tagged completion gives physical shore data, two such
completions provide mutually compatible physical shores. The target of
the second is the repeated actual root on the first, unrounded shore. -/
theorem UniqueCenterFailure.bridge_two_completions (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (dual : PinnedDuality B.G) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2)
    (extract : ∀ (r : Bool → Fin n) (q : Bool → Fin m) (color : Bool),
      (∀ k, ¬ GateTight B e (gateVertex e k) (natural (tagRoot r q k (!color)))) →
      ∀ k, Nonempty (ShoreData B.G (shoreCapacity B.G B.c e side (side (gateVertex e k)))
        (gateVertex e k) (tagRoot r q k (!color)))) :
    ∃ (b : Bool) (s t : Terminal n m)
      (L : ShoreData B.G (shoreCapacity B.G B.c e side (side (gateVertex e b))) (gateVertex e b) s)
      (R : ShoreData B.G (shoreCapacity B.G B.c e side (side (gateVertex e (!b)))) (gateVertex e (!b)) t),
      ∀ i j, dist (L.root i) (R.root j) = 2 := by
  classical
  obtain ⟨b,s,bad,targets⟩ := B.bridge_target_family red blue dual hn hm e oe side across closed
  obtain ⟨r,q,own,_,free⟩ := targets s rfl
  obtain ⟨first⟩ := extract r q s.isLeft free b
  rw [own] at first
  have eq : first.root false = first.root true := Classical.byContradiction (fun ne => bad (first.close ne))
  let t := first.root false
  have same (i : Bool) : first.root i = t := by cases i; rfl; exact eq.symm
  have sideTag (u v : Terminal n m) (far : dist u v = 2) : u.isLeft = v.isLeft := by
    cases u <;> cases v <;> simp_all [dist]
  obtain ⟨rr,qq,_,next,free'⟩ := targets t (sideTag s t (first.far false)).symm
  obtain ⟨second⟩ := extract rr qq s.isLeft free' (!b)
  rw [next] at second
  exact ⟨b,s,t,first,second,fun i j => (same i).symm ▸ second.far j⟩

end
end Multiflow.DoubleClique.Island
