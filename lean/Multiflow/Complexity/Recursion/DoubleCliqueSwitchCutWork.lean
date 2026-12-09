import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedTerminalCuts

/-! The cached terminal cutter returns the same sequence of physical paths
as the original first-terminal splitter. -/
namespace Multiflow.DoubleClique.Sewing
open OptimizedPricing.SparseNewton.Prepared
open private cachedFirst from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
open private FirstTerminal firstTerminal finish_mem from Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts
variable {n m : ℕ} {G : Network n m}

private theorem hit_eq (pre pre' : List (Fin G.nE × Fin G.nV)) (e e' : Fin G.nE)
    (s t : Terminal n m) (rest rest' : List (Fin G.nE × Fin G.nV))
    (clear : ∀ v∈pre.map Prod.snd,∀ a,v≠G.terminal a)
    (clear' : ∀ v∈pre'.map Prod.snd,∀ a,v≠G.terminal a)
    (eq : pre++(e,G.terminal s)::rest=pre'++(e',G.terminal t)::rest') :
    pre=pre' ∧ e=e' ∧ s=t ∧ rest=rest' := by
  induction pre generalizing pre' with
  | nil =>
    cases pre' with
    | nil =>
      obtain ⟨first,tail⟩ := List.cons.inj eq
      exact ⟨rfl,congrArg Prod.fst first,G.terminal_injective (congrArg Prod.snd first),tail⟩
    | cons x xs =>
      have first := List.cons.inj eq
      exact (clear' x.2 List.mem_cons_self s (congrArg Prod.snd first.1).symm).elim
  | cons x xs ih =>
    cases pre' with
    | nil => exact (clear x.2 List.mem_cons_self t (congrArg Prod.snd (List.cons.inj eq).1)).elim
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨rfl,e',s',rest'⟩ := ih ys (fun v h => clear v (.tail _ h)) (fun v h => clear' v (.tail _ h)) tail
      exact ⟨rfl,e',s',rest'⟩

private theorem first_unique {xs : List (Fin G.nE × Fin G.nV)} (a b : FirstTerminal G xs) : a=b := by
  cases a with
  | missing no =>
    cases b with
    | missing => rfl
    | hit pre e root rest eq _ => exact (no _ (by rw [eq];simp) root rfl).elim
  | hit pre e root rest eq clear =>
    cases b with
    | missing no => exact (no _ (by rw [eq];simp) root rfl).elim
    | hit pre' e' root' rest' eq' clear' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hit_eq pre pre' e e' root root' rest rest' clear clear' (eq.symm.trans eq')
      rfl

theorem cutWithWork_eq (roots : Vector (Option (Terminal n m)) G.nV) (cached : roots=owners G)
    (s t : Terminal n m) (xs : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo (G.terminal s) xs (G.terminal t)) (nd : (G.terminal s::xs.map Prod.snd).Nodup) :
    (cutWithWork roots cached s t xs walk nd).val.1=(cutRoutes s t xs walk nd).val := by
  rw [cutWithWork,cutRoutes]
  split
  · subst xs; have same : s=t := G.terminal_injective walk;subst t;rfl
  · rw [first_unique (cachedFirst roots cached xs) (firstTerminal G xs)]
    cases found : firstTerminal G xs with
    | missing no => exact (no _ (finish_mem xs walk (by assumption)) t rfl).elim
    | hit pre e root rest eq clear =>
      dsimp only
      exact congrArg (List.cons _) (cutWithWork_eq roots cached root t rest _ _)
termination_by xs.length
decreasing_by rw [eq];simp;omega

end Multiflow.DoubleClique.Sewing
