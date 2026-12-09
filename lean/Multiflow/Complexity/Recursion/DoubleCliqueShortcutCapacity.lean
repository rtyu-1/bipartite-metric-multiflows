import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorShortcuts
import Mathlib.Data.List.Flatten

/-! The expansion walks of all shared slots and retained full-lane shortcuts
jointly fit the original residual capacities. -/
namespace Multiflow.DoubleClique.GeneratorChannels

open GeneratorAssembly RawPaths
open private slot residual_interval from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels
open private forward first seeds fuel started siteIndex pinned startsAt edge toVertex fromVertex
  from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorShortcuts

variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G)

theorem seed_first_injective : Function.Injective (first G D ps) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ eq
  have site (z : Seed G D ps) : outgoing G (first G D ps z).1 = (siteIndex G).symm z.1 :=
    FullLanePairing.atRank_site .. 
  have same := (site ⟨v,i⟩).symm.trans ((congrArg (fun t : Copy G D ps => outgoing G t.1) eq).trans (site ⟨w,j⟩))
  have roots := (siteIndex G).symm.injective same
  change v=w at roots
  subst w
  have indices := FullLanePairing.startAt_injective (fullWidth G D ps) (incoming G) (outgoing G)
    (pinned G) ((siteIndex G).symm v) eq
  exact Sigma.ext rfl (heq_of_eq indices)

/-- All started chains are disjoint, including those later removed as loops. -/
theorem seed_copies_nodup :
    ((seeds G D ps).flatMap (fun s => (shortcut G D ps s).copies)).Nodup := by
  have seed_nd : (seeds G D ps).Nodup :=
    List.nodup_ofFn.mpr (@finSigmaFinEquiv (G.nV * LaneClass.count n m)
      (fun v => startsAt G D ps ((siteIndex G).symm v))).symm.injective
  have inj : FullLaneChains.InjectiveStep (forward G D ps) :=
    fun h k => FullLanePairing.injective_next _ _ _ _ h k
  apply List.nodup_flatMap.mpr
  refine ⟨fun s _ => FullLaneChains.trace_nodup _ inj _ _ (started G D ps s),?_⟩
  apply seed_nd.imp
  intro s t ne x hs ht
  exact FullLaneChains.disjoint _ inj (started G D ps s) (started G D ps t)
    (fun h => ne (seed_first_injective G D ps h)) _ _ hs ht

theorem shortcut_copies_nodup : ((shortcuts G D ps).flatMap Shortcut.copies).Nodup := by
  have all : (((seeds G D ps).map (shortcut G D ps)).flatMap Shortcut.copies).Nodup := by
    simpa only [List.flatMap_map] using seed_copies_nodup G D ps
  exact all.sublist ((List.filter_sublist (p:=fun r : Shortcut G D ps => decide (r.src≠r.dst))).flatMap Shortcut.copies)

private def measure {α : Type*} (w : α → ℕ) (xs : List α) := (xs.map w).sum

private theorem flat_measure {α β : Type*} (w : β → ℕ) (xs : List α) (p : α → List β) :
    measure w (xs.flatMap p) = measure (fun a => measure w (p a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [measure,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using
      congrArg (measure w (p a) + ·) ih

/-- Count individual traversals, including repeated physical IDs in a single
chain. A physical lane copy pays for at most one such traversal. -/
theorem shortcut_edge_bill (e : Fin G.nE) :
    measure (fun t => if edge G D ps t=e then 1 else 0) ((shortcuts G D ps).flatMap Shortcut.copies) ≤
      ∑ c : Channel n m, numerator G (ReserveCore.tails D ps) (e,c) / D := by
  let w (t : Copy G D ps) : ℕ := if edge G D ps t=e then 1 else 0
  let ts := (shortcuts G D ps).flatMap Shortcut.copies
  have bound : measure w ts ≤ ∑ t, w t := by
    unfold measure
    rw [← List.sum_toFinset _ (shortcut_copies_nodup G D ps)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  apply bound.trans_eq
  rw [Fintype.sum_sigma]
  have each (i : Bundle G) :
      (∑ t : Fin (fullWidth G D ps i), w ⟨i,t⟩) =
        if ((slot G).symm i).1=e then fullWidth G D ps i else 0 := by
    by_cases h : ((slot G).symm i).1=e <;> simp [w,edge,h]
  simp only [each]
  rw [←(slot G).sum_comp (fun i => if ((slot G).symm i).1=e then fullWidth G D ps i else 0)]
  simp only [Equiv.symm_apply_apply,fullWidth]
  change (∑ a : Fin G.nE × Channel n m, if a.1=e then numerator G (ReserveCore.tails D ps) a / D else 0) = _
  rw [Fintype.sum_prod_type]
  have part (j : Fin G.nE) :
      (∑ c : Channel n m, if j=e then numerator G (ReserveCore.tails D ps) (j,c) / D else 0) =
      if j=e then ∑ c : Channel n m, numerator G (ReserveCore.tails D ps) (j,c)/D else 0 := by
    by_cases h : j=e <;> simp [h]
  simp only [part,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- A physical expansion walk for each compressed edge in allocation order. -/
structure Expansion (G : Network n m) where
  src : Fin G.nV
  dst : Fin G.nV
  steps : List (Fin G.nE × Fin G.nV)
  walk : G.WalksTo src steps dst

private def original (e : Fin G.nE) : Expansion G :=
  ⟨(G.edge e).1,(G.edge e).2,[(e,(G.edge e).2)],⟨.inl rfl,rfl⟩⟩

private def chain (r : Shortcut G D ps) : Expansion G :=
  ⟨r.src,r.dst,r.copies.map fun t => (edge G D ps t,toVertex G D ps t),r.path⟩

def expansions (parity : Fin G.nE → Fin 2) : List (Expansion G) :=
  (sharedParents G D ps parity).map (original G) ++ (shortcuts G D ps).map (chain G D ps)

theorem expansion_size (parity : Fin G.nE → Fin 2) :
    (expansions G D ps parity).length = (compressed G D ps parity).nE := by
  simp [expansions,compressed]

def expansion (parity : Fin G.nE → Fin 2) (f : Fin (compressed G D ps parity).nE) : Expansion G :=
  (expansions G D ps parity).get (Fin.cast (expansion_size G D ps parity).symm f)

theorem expansion_ends (parity : Fin G.nE → Fin 2) (f : Fin (compressed G D ps parity).nE) :
    (compressed G D ps parity).edge f = ((expansion G D ps parity f).src,(expansion G D ps parity f).dst) := by
  let ends (x : Expansion G) := (x.src,x.dst)
  have eq : (expansions G D ps parity).map ends =
      (sharedParents G D ps parity).map G.edge ++ (shortcuts G D ps).map fun r => (r.src,r.dst) := by
    simp [expansions,ends,List.map_append,List.map_map,Function.comp_def,original,chain]
  have atId := congrArg (fun xs => xs[f.val]?) eq
  have eb : f.val < ((sharedParents G D ps parity).map G.edge ++
      (shortcuts G D ps).map fun r => (r.src,r.dst)).length := f.isLt
  have lb : f.val < (expansions G D ps parity).length := by rw [expansion_size]; exact f.isLt
  dsimp only at atId
  rw [List.getElem?_eq_getElem eb,List.getElem?_map,List.getElem?_eq_getElem lb] at atId
  exact (Option.some.inj atId).symm

def Expansion.bill (x : Expansion G) (e : Fin G.nE) :=
  (x.steps.map fun z => if z.1 = e then 1 else 0).sum

private theorem shared_bill (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    measure (fun j => if j=e then 1 else 0) (sharedParents G D ps parity) = shared G D ps parity e := by
  let E := @finSigmaFinEquiv G.nE (shared G D ps parity)
  change ((List.ofFn (fun i => (E.symm i).1)).map (fun j => if j=e then 1 else 0)).sum = _
  rw [List.map_ofFn,Fin.sum_ofFn]
  apply (E.symm.sum_comp (fun t : SharedSlot G D ps parity => if t.1=e then 1 else 0)).trans
  rw [Fintype.sum_sigma]
  have each (j : Fin G.nE) : (∑ _i : Fin (shared G D ps parity j), if j=e then 1 else 0) =
      if j=e then shared G D ps parity j else 0 := by by_cases h : j=e <;> simp [h]
  simp only [each,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem sum_expansions (parity : Fin G.nE → Fin 2) (q : Expansion G → ℕ) :
    (∑ f, q (expansion G D ps parity f)) = measure q (expansions G D ps parity) := by
  let E := finCongr (expansion_size G D ps parity).symm
  apply (E.sum_comp (fun i => q ((expansions G D ps parity).get i))).trans
  rw [measure,← List.ofFn_getElem_eq_map,Fin.sum_ofFn]; rfl

/-- All compressed edges can simultaneously traverse their physical expansions
once. This bounds each original edge separately, not just total walk length. -/
theorem expansion_capacity (pos : 0<D) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    (∑ f, (expansion G D ps parity f).bill G e) ≤ ReserveCore.core D ps parity e := by
  rw [sum_expansions G D ps parity (fun x => x.bill G e)]
  let w (t : Copy G D ps) := if edge G D ps t = e then 1 else 0
  have slots (j : Fin G.nE) : (original G j).bill G e = if j=e then 1 else 0 := by
    simp [original,Expansion.bill]
  have path (r : Shortcut G D ps) : (chain G D ps r).bill G e = measure w r.copies := by
    simp [chain,Expansion.bill,measure,w,List.map_map,Function.comp_def]
  have all : measure (fun x : Expansion G => x.bill G e) (expansions G D ps parity) =
      shared G D ps parity e + measure w ((shortcuts G D ps).flatMap Shortcut.copies) := by
    rw [flat_measure,← shared_bill G D ps parity e]
    simp only [measure,expansions,List.map_append,List.sum_append,List.map_map,Function.comp_def,slots,path]
  rw [all]
  let x (c : Channel n m) := numerator G (ReserveCore.tails D ps) (e,c)
  let cap := ReserveCore.core D ps parity e
  have lim : (∑ c, x c / D) ≤ cap := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Finset.sum_mul]
    apply (Finset.sum_le_sum (fun c _ => Nat.div_mul_le_self (x c) D)).trans
    have room := (residual_interval G D pos ps parity e).1
    rw [edge_flow,div_le_iff₀ (show 0 < (D:ℚ) by exact_mod_cast pos)] at room
    rw [show (∑ c, x c) = _ from edge_numerators G (ReserveCore.tails D ps) e]
    exact_mod_cast room
  exact (Nat.add_le_add_left (shortcut_edge_bill G D ps e) _).trans_eq (Nat.sub_add_cancel lim)

end Multiflow.DoubleClique.GeneratorChannels
