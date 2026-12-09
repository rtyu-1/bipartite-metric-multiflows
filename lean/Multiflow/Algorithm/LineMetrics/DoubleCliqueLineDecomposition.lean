import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Multiflow.Model.Networks.Paths
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.Ring.Cast

/-! Decompose an integral transshipment into proper terminal paths. -/
namespace Multiflow.DoubleClique.LineFlow
open Multiflow.ThreeTerminal
open Multiflow.ThreeTerminal.Paths
open private dot realStock endpointSum from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
open private split_at_interior cut_walk from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
open private Reach reach_prepend cut_sum div_sub div_unit unit delta edge_positive from Multiflow.Model.Networks.Paths
open scoped Classical

variable {n m : ℕ} {G : Network n m}

private theorem proper_walk_routes (s t : Terminal n m) (xs : List (E G × V G))
    (hw : G.WalksTo (G.terminal s) xs (G.terminal t)) :
    ∃ R : List (Route G), (R.flatMap Route.steps).Sublist xs ∧
      ∀ p : V G → ℝ, ((R.map fun r => p (G.terminal r.dst) - p (G.terminal r.src)).sum) =
        p (G.terminal t) - p (G.terminal s) := by
  classical
  by_cases eq : s = t
  · subst t
    exact ⟨[],List.nil_sublist _,by simp⟩
  by_cases proper : ∀ v ∈ (xs.map Prod.snd).dropLast, ∀ a, v ≠ G.terminal a
  · obtain ⟨r,src,dst,sub⟩ := Sewing.route_of_walk eq xs hw proper
    exact ⟨[r],by simpa using sub,by simp [src,dst]⟩
  push_neg at proper
  obtain ⟨v,hv,a,rfl⟩ := proper
  obtain ⟨l,e,r,split,nr⟩ := split_at_interior xs hv
  have size : xs.length = l.length + (r.length + 1) := by simp [split]
  rw [split] at hw
  obtain ⟨walkL,walkR⟩ := cut_walk l hw
  have positive := List.length_pos_of_ne_nil nr
  obtain ⟨A,subA,valA⟩ := proper_walk_routes s a (l ++ [(e,G.terminal a)]) walkL
  obtain ⟨B,subB,valB⟩ := proper_walk_routes a t r walkR
  refine ⟨A ++ B,?_,?_⟩
  · rw [split]
    simpa [List.flatMap_append,List.append_assoc] using subA.append subB
  · intro p
    rw [List.map_append,List.sum_append,valA,valB]
    ring
termination_by xs.length
decreasing_by all_goals (simp; omega)

private theorem surplus_path {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (tail head : A → V) (c : A → ℕ) (t : V)
    (ht : divergence tail head (fun a => (c a : ℤ)) t < 0) :
    ∃ s, 0 < divergence tail head (fun a => (c a : ℤ)) s ∧ Reach tail head c s t := by
  classical
  let S := Finset.univ.filter (fun v => Reach tail head c v t)
  have mem (v) : v ∈ S ↔ Reach tail head c v t := by simp [S]
  have tm : t ∈ S := (mem t).2 ⟨[],.nil t,by simp⟩
  have cut : 0 ≤ ∑ v ∈ S, divergence tail head (fun a => (c a : ℤ)) v := by
    rw [cut_sum]
    apply Finset.sum_nonneg
    intro e _
    by_cases hh : head e ∈ S
    · by_cases hp : 0 < c e
      · have out := (mem _).2 (reach_prepend hp ((mem _).1 hh))
        simp [hh,out]
      · have hz : c e = 0 := by omega
        simp [hz]
    · simp [hh]; split <;> simp
  by_contra bad
  have neg : (∑ v ∈ S, divergence tail head (fun a => (c a : ℤ)) v) < 0 := by
    apply Finset.sum_neg'
    · intro v hv
      exact le_of_not_gt (fun pos => bad ⟨v,pos,(mem v).1 hv⟩)
    · exact ⟨t,tm,ht⟩
  omega

private theorem div_total {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (tail head : A → V) (c : A → ℕ) :
    ∑ v, divergence tail head (fun a => (c a : ℤ)) v = 0 := by
  simpa using cut_sum tail head c Finset.univ

private theorem parts_edge_count (rs : List (Route G)) (e : E G) :
    load (realStock (rs.map fun r => (r,1))) e ≤
      ((((rs.flatMap Route.steps).map Prod.fst).count e : ℕ) : ℝ) := by
  induction rs with
  | nil => simp [load,realStock]
  | cons r rs ih =>
    simp only [List.map_cons,realStock,load,List.sum_cons] at ih ⊢
    simp only [List.flatMap_cons,List.map_append,List.count_append,Nat.cast_add]
    refine add_le_add ?_ ih
    by_cases h : r.uses e = true
    · rw [if_pos h]
      have hits : 1 ≤ (r.steps.map Prod.fst).count e :=
        List.count_pos_iff.mpr (List.contains_iff_mem.mp h)
      exact_mod_cast hits
    · simp [h]

private theorem proper_parts {s t : Terminal n m} (es : List (E G)) (head : E G → V G)
    (hw : G.WalksTo (G.terminal s) (es.map fun e => (e,head e)) (G.terminal t))
    (nd : es.Nodup) :
    ∃ L : List (Route G × ℕ),
      (∀ e, load (realStock L) e ≤ (if e ∈ es then 1 else 0 : ℝ)) ∧
      ∀ p : V G → ℝ, endpointSum p (realStock L) = p (G.terminal t) - p (G.terminal s) := by
  obtain ⟨rs,sub,d⟩ := proper_walk_routes s t _ hw
  refine ⟨rs.map fun r => (r,1),?_,?_⟩
  · intro e
    have subids : ((rs.flatMap Route.steps).map Prod.fst).Sublist es := by
      simpa [List.map_map,Function.comp_def] using sub.map Prod.fst
    have h := subids.count_le e
    have hs := parts_edge_count rs e
    have upper := (List.nodup_iff_count_le_one.mp nd) e
    by_cases hit : e ∈ es
    · rw [if_pos hit]
      have hu : (((((rs.flatMap Route.steps).map Prod.fst).count e : ℕ)) : ℝ) ≤ 1 := by
        exact_mod_cast h.trans upper
      exact hs.trans hu
    · rw [if_neg hit]
      have zero := List.count_eq_zero.mpr hit
      rw [zero] at h
      simpa [Nat.eq_zero_of_le_zero h] using hs
  · intro p
    simpa [endpointSum,realStock,List.map_map,Function.comp_def] using d p

private theorem divergence_price {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (tail head : A → V) (f : A → ℤ) (p : V → ℝ) :
    -(∑ v, p v * (divergence tail head f v : ℝ)) =
      ∑ e, (p (head e) - p (tail e)) * (f e : ℝ) := by
  unfold divergence
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_sub,Finset.sum_sub_distrib,mul_ite,sub_mul]

private theorem endpoints_of_nil {V A : Type} {tail head : A → V} {c : A → ℕ}
    {u v : V} (w : Walk tail head c u v []) : u = v := by
  cases w
  rfl

private theorem decompose_directed (tail head : E G → V G)
    (joins : ∀ e, G.Joins e (tail e) (head e)) (c : E G → ℕ)
    (ord : ∀ v, (∀ t, v ≠ G.terminal t) → divergence tail head (fun e => (c e : ℤ)) v = 0) :
    ∃ L : List (Route G × ℕ), (∀ e, load (realStock L) e ≤ (c e : ℝ)) ∧
      ∀ p : V G → ℝ, endpointSum p (realStock L) =
        -(∑ v, p v * (divergence tail head (fun e => (c e : ℤ)) v : ℝ)) := by
  classical
  by_cases flat : ∀ v, divergence tail head (fun e => (c e : ℤ)) v = 0
  · exact ⟨[],by simp [load,realStock],by simp [endpointSum,realStock,flat]⟩
  obtain ⟨t,neg⟩ : ∃ t, divergence tail head (fun e => (c e : ℤ)) t < 0 := by
    by_contra! nonneg
    obtain ⟨v,hv⟩ := Classical.not_forall.mp flat
    have pos := Finset.sum_pos' (fun a (_ : a ∈ Finset.univ) => nonneg a)
      ⟨v,Finset.mem_univ _,lt_of_le_of_ne (nonneg v) (Ne.symm hv)⟩
    rw [div_total] at pos
    omega
  obtain ⟨s,pos,es,walk,nd⟩ := surplus_path tail head c t neg
  have endpoint (v) (nz : divergence tail head (fun e => (c e : ℤ)) v ≠ 0) :
      ∃ u, G.terminal u = v := by
    by_contra! ex
    exact nz (ord v (fun t => Ne.symm (ex t)))
  obtain ⟨a,rfl⟩ := endpoint s pos.ne'
  obtain ⟨b,rfl⟩ := endpoint t neg.ne
  let d e := if e ∈ es then c e - 1 else c e
  have changeD (e) : (d e : ℤ) = c e - unit es e := by
    by_cases he : e ∈ es
    · have hp := edge_positive walk he
      simp [d,unit,he]; omega
    · simp [d,unit,he]
  have diff (v) : divergence tail head (fun e => (d e : ℤ)) v =
      divergence tail head (fun e => (c e : ℤ)) v -
        (delta (G.terminal a) v - delta (G.terminal b) v) := by
    simp_rw [changeD]
    rw [div_sub,div_unit walk nd]
  have lift (v) (ordinary : ∀ t, v ≠ G.terminal t) :
      divergence tail head (fun e => (d e : ℤ)) v = 0 := by
    simp [diff,ord v ordinary,delta,(ordinary a).symm,(ordinary b).symm]
  have directed {u v} {xs : List (E G)} (w : Walk tail head c u v xs) :
      G.WalksTo u (xs.map fun e => (e,head e)) v := by
    induction w with
    | nil => rfl
    | cons e he w ih => exact ⟨joins e,ih⟩
  have uniqueIds : es.Nodup := by
    apply List.Nodup.of_map (f := head)
    exact (List.nodup_cons.mp nd).2
  obtain ⟨R,rb,rp⟩ := proper_parts es head (directed walk) uniqueIds
  obtain ⟨L,lb,lp⟩ := decompose_directed tail head joins d lift
  refine ⟨R++L,?_,?_⟩
  · intro e
    simp only [realStock,List.map_append,load,List.sum_append]
    have one := rb e
    have rest := lb e
    by_cases h : e ∈ es
    · have pc := edge_positive walk h
      have add : (d e : ℝ) + 1 = c e := by exact_mod_cast (show d e + 1 = c e by dsimp [d]; rw [if_pos h]; omega)
      rw [if_pos h] at one
      unfold load realStock at one rest
      linarith
    · rw [if_neg h] at one
      simp only [d,if_neg h] at rest
      unfold load realStock at one rest
      linarith
  · intro p
    simp only [realStock,endpointSum,List.map_append,List.sum_append]
    have r := rp p
    have l := lp p
    unfold endpointSum realStock at r l
    rw [r,l]
    simp_rw [diff]
    push_cast
    simp [delta,mul_sub,Finset.sum_sub_distrib,mul_ite]
    ring
termination_by ∑ e, c e
decreasing_by
  apply Finset.sum_lt_sum
  · intro i _
    dsimp [d]
    split <;> omega
  · have nonempty : es ≠ [] := by
      intro hempty
      have eq := endpoints_of_nil (hempty ▸ walk)
      rw [eq] at pos
      omega
    obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil es nonempty
    refine ⟨e,Finset.mem_univ _,?_⟩
    have ep := edge_positive walk mem
    simp only [d,if_pos mem]; omega

/-- The proof covers every finite pair of terminal sets and retains physical
edge identifiers in the recovered paths. -/
theorem integralDecomposition : IntegralDecomposition := by
  classical
  intro n m G j conservation
  let tail (e : E G) := if 0 ≤ j e then (G.edge e).1 else (G.edge e).2
  let head (e : E G) := if 0 ≤ j e then (G.edge e).2 else (G.edge e).1
  let c (e : E G) := (j e).natAbs
  have sign (p : V G → ℝ) : dot (gradient G p) (fun e => (j e : ℝ)) =
      -(∑ v, p v * (divergence tail head (fun e => (c e : ℤ)) v : ℝ)) := by
    rw [divergence_price]
    unfold dot
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : 0 ≤ j e
    · have nonnegative : 0 ≤ (j e : ℝ) := by exact_mod_cast h
      simp [tail,head,c,h,gradient,Int.cast_natAbs,abs_of_nonneg nonnegative]
    · have negative : (j e : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
      simp [tail,head,c,h,gradient,Int.cast_natAbs,abs_of_neg negative]
      ring
  have ord (v : V G) (o : ∀ t, v ≠ G.terminal t) : divergence tail head (fun e => (c e : ℤ)) v = 0 := by
    have h := conservation v o
    rw [sign] at h
    simpa [ite_mul] using h
  have joins (e : E G) : G.Joins e (tail e) (head e) := by
    by_cases h : 0 ≤ j e <;> simp [Network.Joins,tail,head,h]
  obtain ⟨L,cap,price⟩ := decompose_directed tail head joins c ord
  refine ⟨L,?_,fun p => (sign p).trans (price p).symm⟩
  intro e
  simpa [c,Int.cast_natAbs] using cap e

end Multiflow.DoubleClique.LineFlow
