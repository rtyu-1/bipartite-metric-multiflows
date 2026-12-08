import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledReadWork
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf

/-! Every physical two-pole road emits exactly one integral unit. Normalizing
the graph preserves row weights, so pooled reconstruction has a uniform work
bound on the actual half-grid and center solver outputs. -/
namespace Multiflow.DoubleClique.Island.MidpointGridLeaf
open GeneratorAssembly OptimizedPricing TwoSide.SmallPartDriver
open private terminalAt from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
open private squareSmall scalar from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf
variable {r : ℕ} [NeZero r] {Q : Network 2 r}

omit [NeZero r] in
private theorem emitted (p : Road Q) {z : Route Q × ℕ} (h : route p=some z) : z.2=1 := by
  unfold route at h
  cases ha : terminalAt Q p.left.val with
  | none => simp [ha] at h
  | some a =>
    cases hb : terminalAt Q p.right.val with
    | none => simp [ha,hb] at h
    | some b =>
      simp only [ha,hb,bind,Option.bind] at h
      split at h
      · exact (congrArg Prod.snd (Option.some.inj h)).symm
      · contradiction

omit [NeZero r] in
private theorem terminal_rows (rs : List (Road Q)) {ps : Counts Q} (h : rs.mapM route=some ps) :
    ∀ z∈ps,z.2=1 := by
  induction rs generalizing ps with
  | nil => have eq : []=ps := by simpa using h
           simp [←eq]
  | cons a rs ih =>
    cases ha : route a with
    | none => simp [List.mapM_cons,ha] at h
    | some x =>
      cases hh : rs.mapM route with
      | none => simp [List.mapM_cons,ha,hh] at h
      | some xs =>
        have eq : x::xs=ps := by simpa [List.mapM_cons,ha,hh] using h
        intro z mem
        rw [←eq,List.mem_cons] at mem
        exact mem.elim (fun zs => zs ▸ emitted a ha) (ih hh z)

omit [NeZero r] in
private theorem reduce_rows (query : (H : Network 2 r) → (Fin H.nE→ℕ) → ℕ) (base : ℕ)
    (vs : List (Fin Q.nV)) (rs : List (Road Q)) {ps : Counts Q} (h : reduce query base vs rs=some ps) :
    ∀ z∈ps,z.2=1 := by
  induction vs generalizing rs with
  | nil => exact terminal_rows rs h
  | cons v vs ih =>
    rw [reduce] at h
    split at h
    · rename_i ord
      dsimp only at h
      split at h
      · exact ih _ h
      · cases sel : (options rs v ord).find? (fun ws => query (topology Q ws) (fun _ => 1)==base) with
        | none => simp [sel] at h
        | some ws => exact ih ws (by simpa [sel] using h)
    · exact ih _ h

private theorem small_rows (Q : Network 2 r) (d : Fin Q.nE→ℕ) (unit : ∀ e,d e≤1)
    (eu : InnerEuler Q d) (four : Four Q d) (base : ℕ) (eq : scalar Q d=base) :
    ∀ z∈(squareSmall Q d unit eu four base eq).value.val,z.2=1 := by
  unfold squareSmall
  dsimp only
  split
  · contradiction
  · rename_i ps hit
    exact reduce_rows _ _ _ _ ((MidpointSquareWork.result Q d base).symm.trans hit)

/-- Every retained row of the physical solver, including after switch
normalization and projection, still has one integral unit. -/
theorem square_units (Q : Network 2 r) (d : Fin Q.nE→ℕ) (unit : ∀ e,d e≤1)
    (eu : InnerEuler Q d) (base : ℕ) (eq : scalar Q d=base) :
    ∀ z∈(square Q d unit eu base eq).value.val,z.2=1 := by
  unfold square
  split
  · exact small_rows Q d unit eu _ base eq
  · intro z hz
    dsimp only at hz
    rw [BoundedReduction.project_eq_map] at hz
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hz
    exact small_rows _ _ _ _ _ _ _ x mem

/-- Read a two-pole solution on its original physical edges with the stated
unit-bound, for either scaling of its integral rows. -/
theorem pooled_read_bound {n m : ℕ} (G : Network n m) (tag : Terminal n m→Terminal 2 r)
    (d : Fin G.nE→ℕ) (unit : ∀ e,d e≤1) (eu : InnerEuler (Pooling.network G tag) d)
    (base : ℕ) (eq : scalar (Pooling.network G tag) d=base) (scale : ℕ) :
    let rs := (square (Pooling.network G tag) d unit eu base eq).value
    (Pooling.readCountsWithWork G tag scale rs.val).ops ≤ G.nE*(72*(G.nV+1)^2+2) := by
  let Q := Pooling.network G tag
  let rs := (square Q d unit eu base eq).value
  have pos (x) (h : x∈rs.val) : 0<x.2 := by rw [square_units Q d unit eu base eq x h];decide
  simpa using Pooling.readCountsWithWork_unit G tag (by decide : 0<1) scale rs.val pos unit rs.property.1

end Multiflow.DoubleClique.Island.MidpointGridLeaf
