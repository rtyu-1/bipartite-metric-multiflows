import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Batteries.Tactic.OpenPrivate

/-! Cut a simple physical walk at successive true terminals. Each step
belongs to exactly one resulting route, in its original order. -/
namespace Multiflow.DoubleClique.Sewing

open private terminalAt terminalAt_root from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
open private cut_walk triangle from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
variable {n m : ℕ} {G : Network n m}

private abbrev Steps (G : Network n m) := List (Fin G.nE × Fin G.nV)
private abbrev Clear (xs : Steps G) :=
  ∀ v ∈ xs.map Prod.snd, ∀ k, v ≠ G.terminal k

/-- A run of ordinary steps followed by the first terminal it reaches. -/
private inductive FirstTerminal (G : Network n m) (xs : Steps G) where
  | missing (clear : Clear xs)
  | hit (pre : Steps G) (edge : Fin G.nE) (root : Terminal n m) (rest : Steps G)
      (split : xs = pre ++ (edge,G.terminal root) :: rest) (clear : Clear pre)

private def firstTerminal (G : Network n m) : (xs : Steps G) → FirstTerminal G xs
  | [] => .missing (by simp [Clear])
  | (e,v)::tail => match found : terminalAt G v.val with
    | some z => .hit [] e z.1 tail (by simp [Fin.ext z.2]) (by simp [Clear])
    | none =>
      have ord (t : Terminal n m) : v ≠ G.terminal t := by
        intro eq
        rw [eq,terminalAt_root] at found
        contradiction
      have extend {ys : Steps G} (h : Clear ys) : Clear ((e,v)::ys) := by
        intro w hw t
        rcases List.mem_cons.mp hw with rfl | mem
        · exact ord t
        · exact h _ mem t
      match firstTerminal G tail with
      | .missing clear => .missing (extend clear)
      | .hit pre edge root rest split clear =>
        .hit ((e,v)::pre) edge root rest (congrArg ((e,v) :: ·) split) (extend clear)

private theorem finish_mem {u v : Fin G.nV} (xs : Steps G)
    (walk : G.WalksTo u xs v) (nonempty : xs ≠ []) : v ∈ xs.map Prod.snd := by
  induction xs generalizing u with
  | nil => contradiction
  | cons z zs ih =>
    cases zs with
    | nil => exact List.mem_cons.mpr (.inl walk.2.symm)
    | cons k ks => exact List.mem_cons_of_mem _ (ih walk.2 (List.cons_ne_nil _ _))

/-- The emitted routes partition the simple walk. Encountering an
intermediate terminal can only increase total terminal reward. -/
def cutRoutes (s t : Terminal n m) (xs : Steps G) (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (nd : (G.terminal s :: xs.map Prod.snd).Nodup) :
    {rs : List (Route G) // rs.flatMap Route.steps = xs ∧
      dist s t ≤ (rs.map fun p => dist p.src p.dst).sum} := by
  if empty : xs = [] then
    subst xs
    have same : s = t := G.terminal_injective hw
    subst t
    exact ⟨[],rfl,by cases s <;> simp [dist]⟩
  else
    match firstTerminal G xs with
    | .missing clear => exact False.elim (clear _ (finish_mem xs hw empty) t rfl)
    | .hit pre e root rest split clear =>
      have short : rest.length < xs.length := by rw [split]; simp; omega
      have all := nd
      rw [split,List.map_append,List.map_cons] at all
      have distinct : s ≠ root := by
        intro eq
        exact (List.nodup_cons.mp all).1 (by simp [eq])
      have prev : (G.terminal s :: (pre ++ [(e,G.terminal root)]).map Prod.snd).Nodup := by
        apply all.sublist
        simp only [List.map_append,List.map_cons,List.map_nil]
        exact ((List.Sublist.refl _).append ((List.nil_sublist _).cons₂ _)).cons₂ _
      have next : (G.terminal root :: rest.map Prod.snd).Nodup :=
        (List.nodup_cons.mp all).2.sublist (List.sublist_append_right ..)
      have parts := cut_walk pre (split ▸ hw)
      let r : Route G := ⟨s,root,distinct,pre ++ [(e,G.terminal root)],parts.1,prev,by
        simpa only [List.map_append,List.map_cons,List.map_nil,List.dropLast_concat] using clear⟩
      let more := cutRoutes root t rest parts.2 next
      refine ⟨r :: more.val,?_,?_⟩
      · simpa only [List.flatMap_cons,more.property.1,r,List.append_assoc,List.singleton_append] using split.symm
      · exact (triangle s root t).trans (Nat.add_le_add_left more.property.2 _)
termination_by xs.length

/-- Every emitted route consumes at least one physical step. -/
theorem cutRoutes_length_le (s t : Terminal n m) (xs : Steps G)
    (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (nd : (G.terminal s :: xs.map Prod.snd).Nodup) :
    (cutRoutes s t xs hw nd).val.length ≤ xs.length := by
  have bound (rs : List (Route G)) : rs.length ≤ (rs.flatMap Route.steps).length := by
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r rs ih =>
      have nonempty : r.steps ≠ [] := by
        intro nil
        have walk := r.walksTo
        rw [nil] at walk
        exact r.distinct (G.terminal_injective walk)
      have pos := List.length_pos_iff.mpr nonempty
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  simpa only [(cutRoutes s t xs hw nd).property.1] using bound (cutRoutes s t xs hw nd).val

end Multiflow.DoubleClique.Sewing
