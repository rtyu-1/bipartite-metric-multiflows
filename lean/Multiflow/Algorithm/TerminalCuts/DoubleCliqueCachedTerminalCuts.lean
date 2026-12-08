import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead

/-! Read the shared terminal-owner table once per retained step. An emitted
segment includes the first true terminal reached from the preceding cut. -/
namespace Multiflow.DoubleClique.Sewing
open private FirstTerminal finish_mem from Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts
open private cut_walk triangle from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
open private cachedFirst from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
variable {n m : ℕ} {G : Network n m}

private abbrev Steps := List (Fin G.nE × Fin G.nV)
private abbrev Roots := Vector (Option (Terminal n m)) G.nV

/-- The counter totals the prefix probes executed by `cachedFirst` on each
successive segment. The same run produces all route records and their bill. -/
def cutWithWork (cache : Roots (G:=G)) (cached : cache = OptimizedPricing.SparseNewton.Prepared.owners G)
    (s t : Terminal n m) (xs : Steps (G:=G)) (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (nd : (G.terminal s :: xs.map Prod.snd).Nodup) :
    {r : List (Route G) × ℕ // r.1.flatMap Route.steps = xs ∧
      dist s t ≤ (r.1.map fun p => dist p.src p.dst).sum ∧ r.2 = xs.length} := by
  if empty : xs = [] then
    subst xs
    have same : s = t := G.terminal_injective hw
    subst t
    exact ⟨([],0),rfl,by cases s <;> simp [dist],rfl⟩
  else
    match cachedFirst cache cached xs with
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
      let more := cutWithWork cache cached root t rest parts.2 next
      refine ⟨(r :: more.val.1,pre.length+1+more.val.2),?_,?_,?_⟩
      · simpa only [List.flatMap_cons,more.property.1,r,List.append_assoc,List.singleton_append] using split.symm
      · exact (triangle s root t).trans (Nat.add_le_add_left more.property.2.1 _)
      · change pre.length+1+more.val.2 = _
        rw [more.property.2.2,split,List.length_append,List.length_cons]; omega
termination_by xs.length

end Multiflow.DoubleClique.Sewing
