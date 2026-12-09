import Multiflow.Complexity.Arithmetic.DoubleCliqueChannelWork
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneStock

/-! Place the signed remainder flows and the full shortcut flows on the
allocated edges of the compressed unit graph, then read a physical route
stock with at least the reward of the original generator tails. -/
namespace Multiflow.DoubleClique.GeneratorChannels

open GeneratorAssembly StockLanes RawPaths
open OptimizedPricing.SparseNewton.Prepared (owners owner_some)
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2)

private abbrev Allocation := SharedSlot G D ps parity ⊕ Shortcut G D ps

private def allocations : List (Allocation G D ps parity) :=
  (List.ofFn fun i => Sum.inl ((@finSigmaFinEquiv G.nE (shared G D ps parity)).symm i)) ++
    (shortcuts G D ps).map Sum.inr

private def endpoints : Allocation G D ps parity → Fin G.nV × Fin G.nV :=
  Sum.elim (fun s => G.edge s.1) (fun r => (r.src,r.dst))

private theorem alloc_size : (allocations G D ps parity).length = (compressed G D ps parity).nE := by
  simp [allocations,compressed,sharedParents]

private def allocation (f : Fin (compressed G D ps parity).nE) : Allocation G D ps parity :=
  (allocations G D ps parity).get (Fin.cast (alloc_size G D ps parity).symm f)

private theorem alloc_ends (f : Fin (compressed G D ps parity).nE) :
    (compressed G D ps parity).edge f = endpoints G D ps parity (allocation G D ps parity f) := by
  have eq : (allocations G D ps parity).map (endpoints G D ps parity) =
      (sharedParents G D ps parity).map G.edge ++ (shortcuts G D ps).map fun r => (r.src,r.dst) := by
    simp only [allocations,endpoints,sharedParents,List.map_append,List.map_ofFn,List.map_map,Function.comp_def,
      Sum.elim_inl,Sum.elim_inr]
  have atId := congrArg (fun xs => xs[f.val]?) eq
  have eb : f.val < ((sharedParents G D ps parity).map G.edge ++
      (shortcuts G D ps).map fun r => (r.src,r.dst)).length := f.isLt
  have lb : f.val < (allocations G D ps parity).length := by rw [alloc_size]; exact f.isLt
  dsimp only at atId
  rw [List.getElem?_eq_getElem eb,List.getElem?_map,List.getElem?_eq_getElem lb] at atId
  exact (Option.some.inj atId).symm

private theorem alloc_sum (q : Allocation G D ps parity → ℝ) :
    (∑ f, q (allocation G D ps parity f)) =
      (∑ s : SharedSlot G D ps parity, q (.inl s)) + ((shortcuts G D ps).map (fun r => q (.inr r))).sum := by
  let E := finCongr (alloc_size G D ps parity).symm
  apply (E.sum_comp (fun i => q ((allocations G D ps parity).get i))).trans
  calc
    _ = ((allocations G D ps parity).map q).sum := by
      rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn]; rfl
    _ = _ := by
      simp only [allocations,List.map_append,List.map_ofFn,List.map_map,Function.comp_def,List.sum_append,
        Fin.sum_ofFn]
      exact congrArg (· + _) ((@finSigmaFinEquiv G.nE (shared G D ps parity)).symm.sum_comp
        (fun s => q (.inl s)))

variable (slots : SharedSlot G D ps parity → Class n m → ℤ)

private def coefficient (c : Class n m) : Allocation G D ps parity → ℤ :=
  Sum.elim (fun s => slots s c) (fun r => if shortcutClass G D ps r=c then (D:ℤ) else 0)

/-- Signed class flow indexed by the actual edge IDs of the compressed graph. -/
def compressedFlow (c : Class n m) (f : Fin (compressed G D ps parity).nE) : ℤ :=
  coefficient G D ps parity slots c (allocation G D ps parity f)

theorem compressedFlow_capacity (cap : ∀ s, (∑ c, |slots s c|) ≤ (D:ℤ))
    (f : Fin (compressed G D ps parity).nE) :
    (∑ c, |compressedFlow G D ps parity slots c f|) ≤ (D:ℤ) := by
  unfold compressedFlow
  cases a : allocation G D ps parity f with
  | inl s => exact cap s
  | inr r =>
    simp only [coefficient,Sum.elim_inr,apply_ite abs,abs_of_nonneg (Int.natCast_nonneg D),abs_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,le_refl]

variable (total : ∀ e c, (∑ i : Fin (shared G D ps parity e), slots ⟨e,i⟩ c) = remainderNet G D ps e c)

include total in
theorem compressedFlow_work (c : Class n m) (q : Fin G.nV → ℝ) :
    (∑ f, LineFlow.gradient (compressed G D ps parity) q f *
      (compressedFlow G D ps parity slots c f : ℝ)) = endpointWork G (ReserveCore.tails D ps) c q := by
  let w := fun a : Allocation G D ps parity => (q (endpoints G D ps parity a).2-q (endpoints G D ps parity a).1) *
    (coefficient G D ps parity slots c a : ℝ)
  have edges : (∑ f, LineFlow.gradient (compressed G D ps parity) q f *
      (compressedFlow G D ps parity slots c f : ℝ)) = ∑ f, w (allocation G D ps parity f) := by
    apply Finset.sum_congr rfl
    intro f _
    simp only [LineFlow.gradient,alloc_ends,compressedFlow,w]
  rw [edges,alloc_sum,Fintype.sum_sigma]
  apply Eq.trans _ (channel_work G D ps c q)
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ i : Fin (shared G D ps parity e), LineFlow.gradient G q e * (slots ⟨e,i⟩ c:ℝ)) = _
    rw [←Finset.mul_sum,←Int.cast_sum,total]
  · rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    by_cases same : shortcutClass G D ps r=c <;> simp [w,endpoints,coefficient,same,mul_comm]

include total in
theorem compressedFlow_conserved (c : Class n m) :
    LineFlow.Conserved (compressed G D ps parity) (fun f => (compressedFlow G D ps parity slots c f:ℝ)) := by
  intro v ordinary
  let q := fun u : Fin G.nV => if u=v then (1:ℝ) else 0
  have h := compressedFlow_work G D ps parity slots total c q
  have zero (t : Terminal n m) : q (G.terminal t) = 0 := if_neg (Ne.symm (ordinary t))
  exact h.trans (by simp [endpointWork,zero])

private noncomputable def scoreAt (c : Class n m) (v : Fin G.nV) : ℝ :=
  (owners G)[v.val].elim 0 (fun t => (LaneClass.score c t:ℝ))

private theorem score_pin (c : Class n m) (t : Terminal n m) :
    scoreAt G c (G.terminal t) = (LaneClass.score c t:ℝ) := by
  simp [scoreAt,(owner_some G _ t).mpr rfl]

private theorem score_reward (xs : Counts G) :
    (∑ c, endpointWork G xs c (scoreAt G c)) = (rewardUnits xs:ℝ) := by
  induction xs with
  | nil => simp [endpointWork,rewardUnits]
  | cons a xs ih =>
    simp only [endpointWork,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [score_pin,Finset.sum_ite_eq,Finset.mem_univ,if_true,rewardUnits,List.map_cons,List.sum_cons,
      Nat.cast_add,Nat.cast_mul,add_left_inj]
    congr 1
    exact_mod_cast LaneClass.choose_score a.1.src a.1.dst

/-- Decompose the physical class flows into a compressed integer route stock. -/
def forwardRows : Counts (compressed G D ps parity) :=
  (SparseLaneStock.assemble _ (compressedFlow G D ps parity slots)
    (compressedFlow_conserved G D ps parity slots total)).rows

theorem forwardRows_spec (pos : 0<D) (cap : ∀ s, (∑ c, |slots s c|) ≤ (D:ℤ)) :
    let F := interpret D (forwardRows G D ps parity slots total)
    Feasible (compressed G D ps parity) (fun _ => 1) F ∧ OnGrid D F ∧
      value (interpret D (ReserveCore.tails D ps)) ≤ value F := by
  have lip (c : Class n m) (s t : Terminal n m) :
      scoreAt G c ((compressed G D ps parity).terminal t) -
      scoreAt G c ((compressed G D ps parity).terminal s) ≤ (dist s t : ℝ) := by
    change scoreAt G c (G.terminal t)-scoreAt G c (G.terminal s) ≤ _
    rw [score_pin,score_pin]
    exact_mod_cast LaneClass.score_lipschitz c s t
  obtain ⟨fit,grid,work⟩ := SparseLaneStock.unit_stock (compressedFlow G D ps parity slots) D pos
    (compressedFlow_conserved G D ps parity slots total) (compressedFlow_capacity G D ps parity slots cap)
    (scoreAt G) lip
  refine ⟨fit,grid,?_⟩
  rw [value_interpret]
  simpa only [compressedFlow_work G D ps parity slots total,score_reward] using work

end Multiflow.DoubleClique.GeneratorChannels
