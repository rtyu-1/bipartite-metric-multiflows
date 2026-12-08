import Multiflow.Results.Unweighted.DoubleCliqueHiraiExtended
import Multiflow.Existence.Splitting.DoubleCliqueNaturalReductionFork

/-! Endpoint-preserving physical reductions for the nonmetric commodity
and extended rewards. Loop erasure retains both true endpoints, including
when the expanded path passes through other terminals. -/
namespace Multiflow.DoubleClique.HiraiSplit
open HiraiPaths Island Sewing
open private WalkExpansion.walk from Multiflow.Existence.Reductions.DoubleCliqueNaturalReduction
variable {n m : ℕ} {G H : Network n m}

private theorem count_steps {u v : Fin G.nV} (w : Walk G u v) (e : Fin G.nE) :
    (w.steps.map Prod.fst).count e = w.price (fun j => if j = e then 1 else 0) := by
  induction w with
  | nil => rfl
  | cons j h w ih =>
    by_cases he : j = e <;> simp [Walk.steps,Walk.price,he,ih,Nat.add_comm]

private def hit (p : Path H) (j : Fin H.nE) : ℕ := if p.uses j then 1 else 0

/-- One expanded, loop-erased path consumes no more than the sum of the
physical traversals of the original edge images. Its endpoints are unchanged. -/
theorem expand_path (L : WalkExpansion G H) (p : Path H) :
    ∃ q : Path G, q.src = p.src ∧ q.dst = p.dst ∧
      ∀ e, hit q e ≤ ∑ j, hit p j * L.traversals j e := by
  have existsWalk := WalkExpansion.walk L p.steps p.walksTo
  rw [L.terminal,L.terminal] at existsWalk
  obtain ⟨w,hw⟩ := existsWalk
  obtain ⟨ys,wy,simple,sub⟩ := erase_walk w.steps w.validSteps
  let q : Path G := ⟨p.src,p.dst,p.distinct,ys,wy,simple⟩
  refine ⟨q,rfl,rfl,fun e => ?_⟩
  have counts := (sub.map Prod.fst).count_le e
  rw [count_steps,hw] at counts
  have raw : hit q e = (ys.map Prod.fst).count e := by
    rw [List.count_eq_of_nodup (edges_nodup _ wy simple)]
    simp [q,hit,Path.uses,List.contains_iff_mem]
  rw [raw]
  apply counts.trans_eq
  let a (j : Fin H.nE) := L.traversals j e
  have eq : (p.steps.map fun z => (L.edge z.1).price (fun f => if f=e then 1 else 0)).sum =
      ((p.steps.map Prod.fst).map a).sum := by simp [a,WalkExpansion.traversals,List.map_map,Function.comp_def]
  rw [eq,←List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
  have used : (p.steps.map Prod.fst).toFinset = Finset.univ.filter (fun j => p.uses j = true) := by
    ext j
    simp [Path.uses]
  rw [used,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.uses j = true <;> simp [a,hit,h]

/-- A physical walk expansion keeps every original row weight, for all
terminal rewards at once. This covers both SPUP fork retraction and the
undo operation for edge subdivision. -/
theorem expand_stock (L : WalkExpansion G H) (F : Paths H) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    ∃ Q : Paths G, Q.map Prod.snd = F.map Prod.snd ∧
      (∀ μ, pathValue μ Q = pathValue μ F) ∧
      ∀ e, edgeLoad Q e ≤ ∑ j, edgeLoad F j * L.traversals j e := by
  induction F with
  | nil => exact ⟨[],rfl,fun _ => rfl,by simp [edgeLoad]⟩
  | cons a F ih =>
    obtain ⟨p,w⟩ := a
    obtain ⟨q,hs,ht,priced⟩ := expand_path L p
    obtain ⟨Q,weights,value,loads⟩ := ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
    refine ⟨(q,w)::Q,congrArg (w::·) weights,?_,fun e => ?_⟩
    · intro μ
      change (μ q.src q.dst : ℝ) * w + pathValue μ Q = _
      rw [hs,ht,value]
      rfl
    · have weight : 0 ≤ w := nn (p,w) (by simp)
      have perPath : (hit q e : ℝ) ≤ ∑ j, (hit p j : ℝ) * L.traversals j e := by exact_mod_cast priced e
      have head := mul_le_mul_of_nonneg_left perPath weight
      rw [Finset.mul_sum] at head
      have row (j : Fin H.nE) :
          edgeLoad ((p,w)::F) j * L.traversals j e =
            w * ((hit p j : ℝ) * L.traversals j e) + edgeLoad F j * L.traversals j e := by
        by_cases h : p.uses j = true <;> simp [h,hit,edgeLoad,add_mul]
      simp_rw [row]
      rw [Finset.sum_add_distrib]
      change (if q.uses e then w else 0) + edgeLoad Q e ≤ _
      have headEq : (if q.uses e then w else 0) = w * (hit q e : ℝ) := by
        by_cases h : q.uses e = true <;> simp [h,hit]
      rw [headEq]
      exact add_le_add head (loads e)

theorem transport (L : WalkExpansion G H) {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}
    (capacities : ∀ e, ∑ j, d j * L.traversals j e ≤ c e) {F : Paths H} (v : Valid d F) :
    ∃ Q : Paths G, Valid c Q ∧ (∀ μ, pathValue μ Q = pathValue μ F) ∧
      ∀ k, Grid k F → Grid k Q := by
  obtain ⟨Q,weights,objective,load⟩ := expand_stock L F v.1
  have transfer (P : ℝ → Prop) (holds : ∀ a ∈ F, P a.2) : ∀ a ∈ Q, P a.2 := by
    intro a ha
    have hj : a.2 ∈ Q.map Prod.snd := List.mem_map.mpr ⟨a,ha,rfl⟩
    rw [weights] at hj
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hj
    exact eq ▸ holds b hb
  refine ⟨Q,⟨transfer _ v.1,fun e => (load e).trans ?_⟩,objective,fun k h => transfer (fun w => ∃ z : ℕ, (k : ℝ) * w = z) h⟩
  have comp : (∑ j, edgeLoad F j * L.traversals j e) ≤
      ∑ j, (d j : ℝ) * L.traversals j e :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (v.2 j) (Nat.cast_nonneg _)
  exact comp.trans (by exact_mod_cast capacities e)

theorem restore_fork {c : Fin G.nE → ℕ} {v : Fin G.nV} (D : FourFork G c v)
    {F : Paths D.network} (valid : Valid D.capacity F) :
    ∃ Q : Paths G, Valid c Q ∧ (∀ μ, pathValue μ Q = pathValue μ F) ∧
      ∀ k, Grid k F → Grid k Q :=
  transport D.expansion D.asRows.capacity_account valid

namespace Subdivide
variable (G : Network n m) (e : Fin G.nE)
local notation "S" => Subdivision.network G e

private def old (j : Fin G.nE) : Fin (S).nE := j.castAdd 2
private def half (b : Fin 2) : Fin (S).nE := b.natAdd G.nE

private theorem old_edge (j : Fin G.nE) :
    (S).edge (old G e j) = ((G.edge j).1.castSucc,(G.edge j).2.castSucc) := by
  simp [old,Subdivision.network]

private theorem first_edge : (S).edge (half G e 0) = ((G.edge e).1.castSucc,Fin.last _) := by
  simp [half,Subdivision.network]

private theorem second_edge : (S).edge (half G e 1) = (Fin.last _,(G.edge e).2.castSucc) := by
  simp [half,Subdivision.network]

/-- Expand the selected physical edge to its two halves. -/
private def up : WalkExpansion S G where
  vertex := Fin.castSucc
  terminal _ := rfl
  edge j := if h : j = e then by
      subst j
      exact .cons (half G e 0) (Or.inl (first_edge G e))
        (.cons (half G e 1) (Or.inl (second_edge G e)) (.nil _))
    else .cons (old G e j) (Or.inl (old_edge G e j)) (.nil _)

private def collapse : Fin (S).nV → Fin G.nV := Fin.lastCases (G.edge e).1 (fun i => i)

private def castWalk {u v u' v' : Fin G.nV} (p : Walk G u v) (hu : u = u') (hv : v = v') :
    Walk G u' v' := hu ▸ hv ▸ p

private theorem price_cast {u v u' v' : Fin G.nV} (p : Walk G u v) (hu : u = u') (hv : v = v')
    (l : Fin G.nE → ℕ) : (castWalk G p hu hv).price l = p.price l := by
  subst u' v'
  rfl

private def one (j : Fin G.nE) : Walk G (G.edge j).1 (G.edge j).2 :=
  .cons j (Or.inl (Prod.ext rfl rfl)) (.nil _)

private def oldDown (j : Fin G.nE) : Walk G (collapse G e ((S).edge (old G e j)).1)
    (collapse G e ((S).edge (old G e j)).2) :=
  castWalk G (one G j) (by simp [old_edge,collapse]) (by simp [old_edge,collapse])

private def halfDown (b : Fin 2) : Walk G (collapse G e ((S).edge (half G e b)).1)
    (collapse G e ((S).edge (half G e b)).2) :=
  if hb : b = 0 then
    castWalk G (.nil (G.edge e).1) (by simp [hb,first_edge,collapse]) (by simp [hb,first_edge,collapse])
  else
    have ho : b = 1 := by omega
    castWalk G (one G e) (by simp [ho,second_edge,collapse]) (by simp [ho,second_edge,collapse])

/-- The fresh degree-two vertex contracts to the first old endpoint. Only
the second half is charged to the original edge. -/
private def down : WalkExpansion G S where
  vertex := collapse G e
  terminal _ := by simp [collapse,Subdivision.network]
  edge := Fin.addCases (oldDown G e) (halfDown G e)

private theorem up_count (j : Fin G.nE) (f : Fin (S).nE) :
    (up G e).traversals j f = if j=e then
      (if half G e 0=f then 1 else 0) + (if half G e 1=f then 1 else 0)
    else if old G e j=f then 1 else 0 := by
  by_cases h : j=e
  · subst j
    simp [up,WalkExpansion.traversals,Walk.price]
  · simp [up,WalkExpansion.traversals,Walk.price,h]

private theorem down_old (j f : Fin G.nE) :
    (down G e).traversals (old G e j) f = if j=f then 1 else 0 := by
  simp only [WalkExpansion.traversals,down,old,Fin.addCases_left]
  simp [oldDown,price_cast,one,Walk.price]

private theorem down_half (b : Fin 2) (f : Fin G.nE) :
    (down G e).traversals (half G e b) f = if b=0 then 0 else if e=f then 1 else 0 := by
  simp only [WalkExpansion.traversals,down,half,Fin.addCases_right]
  by_cases hb : b=0 <;> simp [halfDown,hb,price_cast,Walk.price,one]

private theorem up_capacity (c : Fin G.nE → ℕ) (f : Fin (S).nE) :
    ∑ j, c j * (up G e).traversals j f ≤ Subdivision.capacity G e c f := by
  have disj (b : Fin 2) (j : Fin G.nE) : half G e b ≠ old G e j := by
    intro h
    have hh := congrArg Fin.val h
    change G.nE + b.val = j.val at hh
    omega
  have leftEq (i j : Fin G.nE) : old G e i = old G e j ↔ i = j := by
    exact ⟨fun h => Fin.ext (congrArg (fun x : Fin (G.nE+2) => x.val) h),congrArg _⟩
  have rightEq (b d : Fin 2) : half G e b = half G e d ↔ b = d := by
    refine ⟨fun h => Fin.ext ?_,congrArg _⟩
    have hh := congrArg Fin.val h
    simpa [half] using hh
  refine Fin.addCases (fun r => ?_) (fun b => ?_) f
  · change (∑ j, c j * (up G e).traversals j (old G e r)) ≤ _
    have eq (j : Fin G.nE) : c j * (up G e).traversals j (old G e r) =
        if j=r then (if r=e then 0 else c r) else 0 := by
      rw [up_count]
      by_cases h : j=e <;> by_cases k : j=r <;> simp_all [disj,leftEq]
    simp [eq,Subdivision.capacity]
  · change (∑ j, c j * (up G e).traversals j (half G e b)) ≤ _
    have eq (j : Fin G.nE) : c j * (up G e).traversals j (half G e b) =
        if j=e then c e else 0 := by
      rw [up_count]
      by_cases h : j=e
      · have cases : b=0 ∨ b=1 := by omega
        rcases cases with rfl|rfl <;> simp [h,rightEq]
      · simp [h,Ne.symm (disj b j)]
    simp [eq,Subdivision.capacity]

private theorem down_capacity (c : Fin G.nE → ℕ) (f : Fin G.nE) :
    ∑ j, Subdivision.capacity G e c j * (down G e).traversals j f ≤ c f := by
  change (∑ j : Fin (G.nE + 2), _) ≤ _
  rw [Fin.sum_univ_add]
  change (∑ j, Subdivision.capacity G e c (j.castAdd 2) * (down G e).traversals (old G e j) f) +
    (∑ b, Subdivision.capacity G e c (b.natAdd G.nE) * (down G e).traversals (half G e b) f) ≤ _
  simp only [down_old,down_half,Subdivision.capacity,Fin.addCases_left,Fin.addCases_right]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.sum_univ_two]
  by_cases h : f=e <;> simp [h,Ne.symm]

/-- Real competitors lift and descend, with the same objective for any
reward. Both directions preserve every grid. -/
theorem flows (c : Fin G.nE → ℕ) :
    (∀ (F : Paths G), Valid c F → ∃ Q : Paths S,
      Valid (Subdivision.capacity G e c) Q ∧ (∀ μ, pathValue μ Q = pathValue μ F) ∧
        ∀ k, Grid k F → Grid k Q) ∧
    (∀ (F : Paths S), Valid (Subdivision.capacity G e c) F → ∃ Q : Paths G,
      Valid c Q ∧ (∀ μ, pathValue μ Q = pathValue μ F) ∧ ∀ k, Grid k F → Grid k Q) :=
  ⟨fun _ v => transport (up G e) (up_capacity G e c) v,
    fun _ v => transport (down G e) (down_capacity G e c) v⟩

/-- Subdivision is lossless for the actual nonmetric objective, with the same
grid. No prior assertion about the two optimum values enters the proof. -/
theorem indicator_iff (c : Fin G.nE → ℕ) (k : ℕ) :
    IndicatorGrid S (Subdivision.capacity G e c) k ↔ IndicatorGrid G c k := by
  obtain ⟨forward,backward⟩ := flows G e c
  constructor
  · rintro ⟨F,valid,best,grid⟩
    obtain ⟨Q,qv,eq,qg⟩ := backward F valid
    refine ⟨Q,qv,fun H hv => ?_,qg _ grid⟩
    obtain ⟨R,rv,re,_⟩ := forward H hv
    rw [eq,←re commodity]
    exact best R rv
  · rintro ⟨F,valid,best,grid⟩
    obtain ⟨Q,qv,eq,qg⟩ := forward F valid
    refine ⟨Q,qv,fun H hv => ?_,qg _ grid⟩
    obtain ⟨R,rv,re,_⟩ := backward H hv
    rw [eq,←re commodity]
    exact best R rv

end Subdivide

end Multiflow.DoubleClique.HiraiSplit
