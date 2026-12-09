import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRecords

/-! In an all-unit frozen cut, each physical edge/color/side has exactly
one matching atomic path end. Locate it directly in the submitted rows. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Recovery LocalStocks PortGeometry GeneratorAssembly
open private good from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing

variable {n m p q : ℕ} {G : Network n m}

def endpointId (r : RawPaths.Record) (last : Bool) : Option ℕ :=
  if last then r.edges.getLast? else r.edges.head?

/-- Return the local unit row number and whether its last end is used. -/
def lookup {l : ℕ} (rows : Fin l → RawPaths.Record) (copy : ℕ) : Option (Fin l × Bool) :=
  ((List.finRange l).flatMap fun i => [(i,false),(i,true)]).find?
    fun t => endpointId (rows t.1) t.2 == some copy

private theorem lookup_one {l : ℕ} (rows : Fin l → RawPaths.Record) (copy : ℕ)
    (a : Fin l × Bool) (hit : endpointId (rows a.1) a.2 = some copy)
    (unique : ∀ b : Fin l × Bool, endpointId (rows b.1) b.2 = some copy → b = a) :
    lookup rows copy = some a := by
  unfold lookup
  generalize h : List.find? _ _ = result
  cases result with
  | none =>
    have mem : a ∈ ((List.finRange l).flatMap fun i => [(i,false),(i,true)]) := by
      rcases a with ⟨i,s⟩
      cases s <;> simp [List.finRange]
    exact False.elim (by simpa [hit] using List.find?_eq_none.mp h a mem)
  | some b =>
    congr 1
    exact unique b (by simpa using List.find?_some h)

private theorem endId_correct {V : Finset (Fin G.nV)} {label : Fin G.nE → Bool → Terminal p q}
    (r : Route (localNetwork G V label)) (s : Bool) :
    endpointId (RawPaths.render (r,1)) s = some (copyId G ((segmentOf r).arm s).key).val := by
  have ids : (RawPaths.render (r,1)).edges = ((segmentOf r).keys.map (copyId G)).map Fin.val := by
    change (r.steps.map fun step => step.1.val) = _
    rw [← (segmentOf_spec r).2.2,List.map_map]
    rfl
  cases s <;> simp [endpointId,ids,Segment.arm,Segment.keys,List.map_append]
  rw [← List.cons_append,List.getLast?_append]
  rfl

variable (B : Instance n m) (D : LocalStocks B.G B.c)
variable (atom : D.Atomic) (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))

include atom sat

/-- Half a unit on this side is exactly one physical occurrence. -/
theorem fiber_card_one (k : Key (G := B.G) (pricedSleeve B.c)) (s : Bool) :
    Fintype.card (D.Fiber (pricedSleeve B.c) (good B) k s) = 1 := by
  classical
  have h := D.fiber_mass (pricedSleeve B.c) (fun _ => 1/2) (good B) sat k s
  simp only [atom.end_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,amount,B.one,
    Nat.cast_one,one_mul] at h
  have hc : (Fintype.card (D.Fiber (pricedSleeve B.c) (good B) k s) : ℝ) = 1 := by
    cases hs : k.val.2 <;> simp only [hs,Bool.false_eq_true,if_false,if_true] at h <;> linarith
  exact_mod_cast hc

/-- A scan of first/last copy IDs finds each particular typed physical
port. This also proves that all valid matching tables agree. -/
theorem lookup_fiber (k : Key (G := B.G) (pricedSleeve B.c)) (s : Bool)
    (a : D.Fiber (pricedSleeve B.c) (good B) k s) :
    let F := D.stock (region (pricedSleeve B.c) (good B) k s)
    lookup (fun i => RawPaths.render ((F.get i).1,1)) (copyId B.G k.val).val = some (a.1,a.2.val) := by
  let F := D.stock (region (pricedSleeve B.c) (good B) k s)
  apply lookup_one
  · exact (endId_correct (F.get a.1).1 a.2.val).trans (by rw [a.2.property])
  · rintro ⟨i,b⟩ h
    rw [endId_correct] at h
    have key := (copyId B.G).injective (Fin.ext (Option.some.inj h))
    let entry : D.Fiber (pricedSleeve B.c) (good B) k s := ⟨i,b,key⟩
    have same := (Fintype.card_le_one_iff.mp (fiber_card_one B D atom sat k s).le) entry a
    exact congrArg (fun v : D.Fiber (pricedSleeve B.c) (good B) k s => (v.1,v.2.val)) same

/-- The definition used to produce the actual parent network stock and
the executable row lookup agree on every port that it pairs. -/
theorem lookup_mate (k : Key (G := B.G) (pricedSleeve B.c))
    (a : D.Fiber (pricedSleeve B.c) (good B) k false) :
    let paired := D.atomMates (good := good B) atom sat ⟨k,a⟩
    let F := D.stock (region (pricedSleeve B.c) (good B) k true)
    lookup (fun i => RawPaths.render ((F.get i).1,1)) (copyId B.G k.val).val =
      some (paired.2.1,paired.2.2.val) :=
  lookup_fiber B D atom sat k true (D.atomMates (good := good B) atom sat ⟨k,a⟩).2

end Multiflow.DoubleClique.Island.Frozen
