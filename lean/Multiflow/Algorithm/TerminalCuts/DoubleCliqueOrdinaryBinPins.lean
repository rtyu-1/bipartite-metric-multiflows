import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBins

/-! A single exact parent label prices every ordinary component. Replacing
the labels on any chosen set of components changes only that set's bill.
This also transports all minimizing pins needed for the frozen boundary. -/
namespace Multiflow.DoubleClique.Island.OrdinaryBins.Bins
open CutParity EdgePriceQuery OptimizedPricing
open private total from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
open private mem_support from Multiflow.Optimization.Pricing.DoubleCliqueBatchPriceQuery
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} (B : Bins G c)

private def slice (keep : Fin G.nV→Prop) [DecidablePred keep] (e : Fin G.nE) := if keep (B.owner e) then c e else 0

private def paste (keep : Fin G.nV→Prop) [DecidablePred keep] (g f : Pinned G) : Pinned G :=
  ⟨fun x => if keep (B.group x) then g.val x else f.val x,fun t => by simp [g.property,f.property]⟩

private theorem see (keep : Fin G.nV→Prop) [DecidablePred keep] (g f : Pinned G) (e : Fin G.nE) (pos : 0<c e)
    (x : Fin G.nV) (incident : (G.edge e).1=x ∨ (G.edge e).2=x) :
    (B.paste keep g f).val x=if keep (B.owner e) then g.val x else f.val x := by
  by_cases ord : Ordinary G x
  · simp only [paste,B.incident e pos x ord incident]
  · unfold Ordinary at ord
    push_neg at ord
    obtain ⟨t,rfl⟩ := ord
    simp only [(B.paste keep g f).property,g.property,f.property,ite_self]

private theorem price (keep : Fin G.nV→Prop) [DecidablePred keep] (g f : Pinned G) :
    pinnedCost c (B.paste keep g f)+pinnedCost (B.slice keep) f =
      pinnedCost c f+pinnedCost (B.slice keep) g := by
  unfold pinnedCost dualCost
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases pos : 0<c e
  · have a := B.see keep g f e pos _ (.inl rfl)
    have b := B.see keep g f e pos _ (.inr rfl)
    by_cases chosen : keep (B.owner e) <;> simp [lengthOf,a,b,slice,chosen,add_comm]
  · simp [slice,Nat.eq_zero_of_not_pos pos]

private theorem keep_min (keep : Fin G.nV→Prop) [DecidablePred keep] (f : Pinned G) (old : f∈minimizers G c) :
    f∈minimizers G (B.slice keep) := by
  apply (mem_minimizers _ _).mpr
  intro g
  have ge := (mem_minimizers c f).mp old (B.paste keep g f)
  linarith [B.price keep g f]

theorem mask_min (q : Fin G.nV) (f : Pinned G) (old : f∈minimizers G c) : f∈minimizers G (B.mask q) :=
  B.keep_min (·=q) f old

/-- The cached scalar of each child is read from the same parent pin. -/
theorem cached_value (q : Fin G.nV) (hn : 0<n) (hm : 0<m) (f : Pinned G) (old : f∈minimizers G c)
    (F : Stock G) (best : Optimal G (B.mask q) F) : (bill (B.mask q) f:ℝ)=2*value F := by
  rw [bill_cast,tight_at_minimizer (B.mask q) (pinned_minmax G hn hm) best (B.mask_min q f old)]

private theorem extend_min (q : Fin G.nV) (g f : Pinned G) (localMin : g∈minimizers G (B.mask q))
    (old : f∈minimizers G c) : B.paste (·=q) g f∈minimizers G c := by
  have equal := ((mem_minimizers _ _).mp localMin f).antisymm ((mem_minimizers _ _).mp (B.mask_min q f old) g)
  have sum := B.price (·=q) g f
  change pinnedCost c _+pinnedCost (B.mask q) f=pinnedCost c f+pinnedCost (B.mask q) g at sum
  have stay : pinnedCost c (B.paste (·=q) g f)=pinnedCost c f := by linarith
  exact (mem_minimizers _ _).mpr fun p => stay.trans_le ((mem_minimizers c f).mp old p)

theorem mask_core (q : Fin G.nV) (f : Pinned G) (old : f∈minimizers G c)
    (core : ∀ g∈minimizers G c,∀ v,Ordinary G v → CoreSite (g.val v))
    (g : Pinned G) (min : g∈minimizers G (B.mask q)) (v : Fin G.nV) (ord : Ordinary G v)
    (here : B.group v=q) : CoreSite (g.val v) := by
  simpa [paste,here] using core _ (B.extend_min q g f min old) v ord

theorem positive_iff (q : Fin G.nV) (f : Pinned G) (old : f∈minimizers G c)
    (j : Fin G.nE) (live : 0<c j) (here : B.owner j=q) :
    0<cutLength (B.mask q) j ↔ 0<cutLength c j := by
  rw [mem_support,mem_support]
  constructor
  · rintro ⟨g,min,pos⟩
    have a := B.see (·=q) g f j live _ (.inl rfl)
    have b := B.see (·=q) g f j live _ (.inr rfl)
    exact ⟨_,B.extend_min q g f min old,by simpa only [edgeLength,a,b,here,if_true] using pos⟩
  · rintro ⟨g,min,pos⟩
    exact ⟨g,B.mask_min q g min,pos⟩

/-- An arbitrary optimum of a bin extends to a parent optimum. Its colors
on this bin's live physical edges are unchanged. -/
theorem extend_stock (q : Fin G.nV) (hn : 0<n) (hm : 0<m) (f : Pinned G) (old : f∈minimizers G c)
    (F : Stock G) (opt : Optimal G (B.mask q) F) :
    ∃ A : Stock G,Optimal G c A ∧ ∀ j,B.owner j=q → ∀ b,tagColorLoad A j (fun p => terminalBlue p.src) b=
      tagColorLoad F j (fun p => terminalBlue p.src) b := by
  let d := B.slice (·≠q)
  obtain ⟨J,best,_⟩ := (BoundedQuery.physical_optimum hn hm d).1
  have split (j) : B.mask q j + d j=c j := by by_cases h : B.owner j=q <;> simp [mask,d,slice,h]
  have p := tight_at_minimizer _ (pinned_minmax G hn hm) opt (B.mask_min q f old)
  have s := tight_at_minimizer d (pinned_minmax G hn hm) best (B.keep_min (·≠q) f old)
  have gain : value (F++J)=pinnedCost c f := by
    have add : value (F++J)=value F+value J := by simp [value]
    rw [add,p,s]
    unfold pinnedCost dualCost
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [←mul_add,←Nat.cast_add,split]
  refine ⟨F++J,⟨⟨fun z hz => (List.mem_append.mp hz).elim (opt.1.1 z) (best.1.1 z),fun j => ?_⟩,
    fun H fit => (weakDuality (pinned_admissible _ f.property) fit).trans_eq gain.symm⟩,?_⟩
  · have h := add_le_add (opt.1.2 j) (best.1.2 j)
    simpa [load,←Nat.cast_add,split] using h
  · intro j here b
    have cap := best.1.2 j
    simp [d,slice,here] at cap
    let col := fun p : Route G => terminalBlue p.src
    have loads := tagColorLoad_add J j col
    have red := tagColorLoad_nonneg J best.1.1 j col false
    have blue := tagColorLoad_nonneg J best.1.1 j col true
    have zero : tagColorLoad J j col b=0 := by cases b <;> linarith
    exact (show tagColorLoad (F++J) j col b=tagColorLoad F j col b+tagColorLoad J j col b by
        simp [tagColorLoad,total]).trans (by rw [zero,add_zero])

theorem mask_frozen (q : Fin G.nV) (hn : 0<n) (hm : 0<m) (f : Pinned G) (old : f∈minimizers G c)
    (cut : List (Fin G.nE)) (before : PositiveSweep.Correct c (.frozen cut)) :
    PositiveSweep.Correct (B.mask q) (.frozen (cut.filter (fun e => B.owner e=q))) := by
  have keep (e) : e∈cut.filter (fun e => B.owner e=q) ↔
      IsOrdinaryEdge G e ∧ 0<B.mask q e ∧ 0<cutLength (B.mask q) e := by
    by_cases h : B.owner e=q
    · simp only [List.mem_filter,decide_eq_true_eq,h,and_true,before.1,mask,if_true]
      exact and_congr_right fun _ => and_congr_right fun live => (B.positive_iff q f old e live h).symm
    · simp [h,mask]
  have half (F : Stock G) (opt : Optimal G (B.mask q) F) : PositiveSweep.HalfOn F (cut.filter (fun e => B.owner e=q)) := by
    intro j hj
    obtain ⟨mem,inside⟩ := List.mem_filter.mp hj
    obtain ⟨A,good,same⟩ := B.extend_stock q hn hm f old F opt
    have both := before.2.1 A good j mem
    exact ⟨(same j (of_decide_eq_true inside) false).symm.trans both.1,(same j (of_decide_eq_true inside) true).symm.trans both.2⟩
  obtain ⟨_,_,F,best,_,slack⟩ := all_minimizers_price (B.mask q) (pinned_minmax G hn hm)
  exact ⟨keep,half,F,best,half F best,slack⟩

end Multiflow.DoubleClique.Island.OrdinaryBins.Bins
