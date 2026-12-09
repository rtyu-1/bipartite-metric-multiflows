import Multiflow.Existence.Splitting.DoubleCliqueNaturalReductionSplit

/-! From one lossless real fork to a full four-valent split. -/
namespace Multiflow.DoubleClique.Island
variable {n m : ℕ}

namespace Subdivision
variable (G : Network n m) (e : Fin G.nE)

/-- Replace a live edge by two equally capacitated edges through a fresh
ordinary degree-two vertex. The original record has capacity zero. -/
def network : Network n m where
  nV := G.nV + 1
  nE := G.nE + 2
  terminal s := (G.terminal s).castSucc
  terminal_injective _ _ h := G.terminal_injective (Fin.castSucc_injective _ h)
  edge := Fin.addCases (fun j => ((G.edge j).1.castSucc,(G.edge j).2.castSucc))
    (fun i => if i = 0 then ((G.edge e).1.castSucc,Fin.last _)
      else (Fin.last _,(G.edge e).2.castSucc))

def capacity (c : Fin G.nE → ℕ) : Fin (network G e).nE → ℕ :=
  Fin.addCases (fun j => if j = e then 0 else c j) (fun _ => c e)

private def extend (g : Pinned G) : Pinned (network G e) :=
  ⟨Fin.lastCases (g.val (G.edge e).1) g.val,fun t => by simp [network,g.property]⟩

private theorem cost_extend (c : Fin G.nE → ℕ) (g : Pinned G) :
    pinnedCost (capacity G e c) (extend G e g) = pinnedCost c g := by
  classical
  let w (j : Fin G.nE) := lengthOf (G := G) g.val j * (c j : ℝ)
  unfold pinnedCost dualCost
  change (∑ j : Fin (G.nE + 2), _) = _
  rw [Fin.sum_univ_add]
  have old (j : Fin G.nE) :
      lengthOf (G := network G e) (extend G e g).val (j.castAdd 2) *
        (capacity G e c (j.castAdd 2) : ℝ) =
      if j = e then 0 else w j := by
    by_cases h : j = e <;> simp [capacity,h,lengthOf,network,extend,w]
  simp_rw [old]
  have self : siteDist (g.val (G.edge e).1) (g.val (G.edge e).1) = 0 :=
    (siteDist_eq_zero _ _).2 rfl
  have extra : (∑ i : Fin 2, lengthOf (G := network G e) (extend G e g).val (i.natAdd G.nE) *
      (capacity G e c (i.natAdd G.nE) : ℝ)) = w e := by
    simp [Fin.sum_univ_two,capacity,network,extend,lengthOf,w,self]
  rw [extra]
  change (∑ j, if j = e then 0 else w j) + w e = ∑ j, w j
  calc
    _ = (∑ j, if j = e then 0 else w j) + (∑ j, if j = e then w j else 0) := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = e <;> simp [h]

/-- Suppressing the remaining two equal arms retains the real optimum.
For any child dual labeling, copying one endpoint's label onto the new
vertex keeps its cost exactly equal. -/
theorem real_suppress (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (S : Stock (network G e)) (valid : Feasible _ (capacity G e c) S) :
    ∃ F : Stock G, Feasible G c F ∧ value S ≤ value F := by
  obtain ⟨F,g,hf,hc,tight⟩ := dual (fun j => (c j : ℝ)) (fun j => Nat.cast_nonneg _)
  change value F = pinnedCost c g at tight
  refine ⟨F,⟨hf,hc⟩,?_⟩
  have bound := weakDuality (pinned_admissible (extend G e g).val (extend G e g).property) valid
  change value S ≤ pinnedCost (capacity G e c) (extend G e g) at bound
  rwa [cost_extend,← tight] at bound

end Subdivision

variable {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- Any specified pair of distinct positive incident edge records at a
loopless four-valent site extends to a physical full pairing. Parallel
edges are distinguished throughout. -/
theorem fourFork_starting_at (normal : UnitFour G c) (ordinary : ∀ t, v ≠ G.terminal t)
    (loopless : ∀ e, 0 < c e → G.edge e ≠ (v,v))
    (a b : Fin G.nE) (ne : a ≠ b) (ha : 0 < c a) (hb : 0 < c b)
    (ia : (G.edge a).1 = v ∨ (G.edge a).2 = v) (ib : (G.edge b).1 = v ∨ (G.edge b).2 = v) :
    ∃ D : FourFork G c v, D.arm (0,false) = a ∧ D.arm (0,true) = b := by
  classical
  let T := Finset.univ.filter fun e => 0 < c e ∧ ((G.edge e).1 = v ∨ (G.edge e).2 = v)
  have mem (e) : e ∈ T ↔ 0 < c e ∧ ((G.edge e).1 = v ∨ (G.edge e).2 = v) := by simp [T]
  have degree_count : degree G c v = T.card := by
    unfold degree
    calc
      _ = ∑ e : Fin G.nE, if e ∈ T then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases live : 0 < c e
        · have unit : c e = 1 := by have := normal.1 e; omega
          have no : ¬((G.edge e).1 = v ∧ (G.edge e).2 = v) :=
            fun h => loopless e live (Prod.ext h.1 h.2)
          by_cases l : (G.edge e).1 = v <;> by_cases r : (G.edge e).2 = v <;>
            simp_all only [mem,if_pos,if_neg,and_self,or_self,true_or,or_true,false_or,
              or_false,true_and,false_and,not_true_eq_false,not_false_eq_true]
        · have z : c e = 0 := by omega
          simp [mem,live,z]
      _ = _ := by simp
  have size : Fintype.card (Fin 2 × Bool) = Fintype.card T := by
    rw [Fintype.card_coe,← degree_count,normal.2 v ordinary]
    decide
  let start : Fin 2 × Bool := (0,false)
  let next : Fin 2 × Bool := (0,true)
  let p : T := ⟨a,(mem _).2 ⟨ha,ia⟩⟩
  let q : T := ⟨b,(mem _).2 ⟨hb,ib⟩⟩
  let E := Fintype.equivOfCardEq size
  let F := E.trans (Equiv.swap (E start) p)
  have fs : F start = p := by simp [F]
  have fn : p ≠ F next := by
    intro eq
    have : start = next := F.injective (fs.trans eq)
    exact Bool.noConfusion (congrArg Prod.snd this)
  have pq : p ≠ q := fun eq => ne (congrArg Subtype.val eq)
  let P := F.trans (Equiv.swap (F next) q)
  have ps : P start = p := by simp [P,fs,Equiv.swap_apply_of_ne_of_ne fn pq]
  have pn : P next = q := by simp [P]
  have other (i : Fin 2 × Bool) : ∃ u, u ≠ v ∧ G.Joins (P i).val v u := by
    obtain ⟨pos,l|r⟩ := (mem _).1 (P i).property
    · exact ⟨_,fun h => loopless _ pos (Prod.ext l h),Or.inl (Prod.ext l rfl)⟩
    · exact ⟨_,fun h => loopless _ pos (Prod.ext h r),Or.inr (Prod.ext rfl r)⟩
  choose neighbor away joined using other
  let D : FourFork G c v := {
    ordinary := ordinary
    arm := ⟨fun i => (P i).val,fun _ _ h => P.injective (Subtype.ext h)⟩
    neighbor := neighbor
    away := away
    joined := joined
    live := fun i => by
      change c (P i).val = 1
      have pos := ((mem _).1 (P i).property).1
      have bound := normal.1 (P i).val
      omega
    cover := fun e he hi => by
      let t : T := ⟨e,(mem _).2 ⟨he,hi⟩⟩
      exact ⟨P.symm t,congrArg Subtype.val (P.apply_symm_apply t)⟩ }
  exact ⟨D,congrArg Subtype.val ps,congrArg Subtype.val pn⟩

namespace FourFork
variable (D : FourFork G c v)

/-- The first fork has been split, while the second pair remains joined
through the single ordinary vertex of degree two. -/
noncomputable def singleNetwork := Subdivision.network D.network ((1 : Fin 2).natAdd G.nE)
noncomputable def partialCapacity := Subdivision.capacity D.network ((1 : Fin 2).natAdd G.nE) D.capacity

/-- At splitting capacity two, Hirai deletes the new edge between the
two degree-two vertices. Subdivide both chords to keep these vertices.
The old zero-capacity records carry no positive route. -/
noncomputable def separatedNetwork := Subdivision.network D.singleNetwork
  (((0 : Fin 2).natAdd G.nE).castAdd 2)

noncomputable def separatedCapacity := Subdivision.capacity D.singleNetwork
  (((0 : Fin 2).natAdd G.nE).castAdd 2) D.partialCapacity

theorem complete_lossless (dual : PinnedDuality D.network) (F : Stock D.singleNetwork)
    (feas : Feasible D.singleNetwork D.partialCapacity F) :
    ∃ S : Stock D.network, Feasible D.network D.capacity S ∧ value F ≤ value S :=
  Subdivision.real_suppress _ _ _ dual F feas

end FourFork

/-- Scalar conclusion of Hirai, *Bounded fractionality of the multiflow
feasibility problem for demand graph K₃ + K₃ and related maximization
problems*, Proposition 3.6. In the definition of splitting capacity (Figure
7), ατ = 2 means that deleting the link between the two new degree-two
sites preserves the real maximum. Here the two split sites are fresh
indices and unchanged live edge records retain their identity. Ignoring
zero-capacity records and renumbering the four arms gives Hirai's Gτ,₂.
The objective uses half the paper's doubled metric on both graphs.

This is a proposition supplied as an input. Size, integrality, and any
grid guarantee for the separated graph are absent from its conclusion.
See https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1645revision.pdf
(Figure 7 and Proposition 3.6). -/
def SingleSplittableFork (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) : Prop :=
  ∃ D : FourFork G c v, ∀ F : Stock G, Optimal G c F →
    ∃ S : Stock D.separatedNetwork, Feasible D.separatedNetwork D.separatedCapacity S ∧ value F ≤ value S

/-- Once one splittable fork is available, strong duality and explicit
degree-two suppression supply the real stock used by the grid lift. -/
theorem naturalFork_of_single (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned G) (minimal : f ∈ minimizers G c) (one : SingleSplittableFork G c v) :
    ∃ D : FourFork G c v, ∃ S : Stock D.network, Feasible D.network D.capacity S ∧
      pinnedCost c f ≤ value S := by
  obtain ⟨F,g,nn,cap,eq⟩ := dual G (fun e => (c e : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value F = pinnedCost c g at eq
  have feasible : Feasible G c F := ⟨nn,cap⟩
  have optimal : Optimal G c F := ⟨feasible,fun R hR =>
    (weakDuality (pinned_admissible g.val g.property) hR).trans_eq eq.symm⟩
  obtain ⟨D,split⟩ := one
  obtain ⟨P,valid,hP⟩ := split F optimal
  obtain ⟨Q,live,hQ⟩ := Subdivision.real_suppress D.singleNetwork
    (((0 : Fin 2).natAdd G.nE).castAdd 2) D.partialCapacity (dual _) P valid
  obtain ⟨S,good,hS⟩ := D.complete_lossless (dual _) Q live
  exact ⟨D,S,good,((mem_minimizers c f).1 minimal g).trans
    (eq.symm.le.trans (hP.trans (hQ.trans hS)))⟩

/-- Specialized scalar content of Hirai, Proposition 3.6. Positive
self-loops at the chosen vertex are excluded explicitly. -/
def NaturalSingleForks (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  ∀ f ∈ minimizers G c, ∀ v, (∀ t, v ≠ G.terminal t) →
    (∀ e, 0 < c e → G.edge e ≠ (v,v)) →
    (∃ t, f.val v = natural t) → SingleSplittableFork G c v

theorem naturalForkLossless_of_single (dual : ∀ H : Network n m, PinnedDuality H)
    (forks : NaturalSingleForks G c)
    (loopless : ∀ v, (∀ t, v ≠ G.terminal t) → ∀ e, 0 < c e → G.edge e ≠ (v,v)) :
    NaturalForkLossless G c := by
  intro f minimal v ordinary label
  exact naturalFork_of_single dual f minimal (forks f minimal v ordinary (loopless v ordinary) label)

end Multiflow.DoubleClique.Island
