import Multiflow.Model.Networks.Network
import Multiflow.Model.Networks.Transshipment

/-! Decomposition of integral transshipments into simple unit paths. -/

namespace Multiflow.ThreeTerminal
namespace Paths

variable {V E : Type*}

/-- Directed edges of positive integral multiplicity. -/
inductive Walk (tail head : E → V) (c : E → ℕ) : V → V → List E → Prop where
  | nil (v) : Walk tail head c v v []
  | cons (e) {t es} (h : 0 < c e) (w : Walk tail head c (head e) t es) :
      Walk tail head c (tail e) t (e :: es)

private theorem suffix_of_mem {tail head : E → V} {c : E → ℕ} {s t x : V} {es : List E}
    (w : Walk tail head c s t es) (nd : (s :: es.map head).Nodup)
    (hx : x ∈ s :: es.map head) :
    ∃ zs, Walk tail head c x t zs ∧ (x :: zs.map head).Nodup := by
  induction w with
  | nil v => simp only [List.map_nil, List.mem_singleton] at hx; subst x; exact ⟨[], .nil _, nd⟩
  | cons e h w ih =>
    rcases List.mem_cons.mp hx with hxe | hx
    · subst x; exact ⟨_, .cons e h w, nd⟩
    · exact ih (List.nodup_cons.mp nd).2 hx

private def Reach (tail head : E → V) (c : E → ℕ) (s t : V) : Prop :=
  ∃ es, Walk tail head c s t es ∧ (s :: es.map head).Nodup

private theorem reach_prepend {tail head : E → V} {c : E → ℕ} {t : V} {e : E}
    (he : 0 < c e) (hr : Reach tail head c (head e) t) : Reach tail head c (tail e) t := by
  obtain ⟨es,w,nd⟩ := hr
  by_cases hx : tail e ∈ head e :: es.map head
  · exact suffix_of_mem w nd hx
  · exact ⟨e :: es, .cons e he w, List.nodup_cons.mpr ⟨hx,nd⟩⟩

private theorem cut_sum [DecidableEq V] [Fintype E] [Fintype V] (tail head : E → V) (c : E → ℕ)
    (S : Finset V) :
    ∑ v ∈ S, divergence tail head (fun e => (c e : ℤ)) v =
      ∑ e, ((if tail e ∈ S then (c e : ℤ) else 0) - (if head e ∈ S then (c e : ℤ) else 0)) := by
  unfold divergence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [Finset.sum_sub_distrib, eq_comm]

/-- If the source has all net surplus, every vertex of negative divergence
is reachable by a simple positive-flow path. -/
theorem exists_positive_path [DecidableEq V] [Fintype E] [Fintype V] (tail head : E → V) (c : E → ℕ)
    {s t : V} (ht : divergence tail head (fun e => (c e : ℤ)) t < 0)
    (others : ∀ v, v ≠ s → divergence tail head (fun e => (c e : ℤ)) v ≤ 0) :
    ∃ es, Walk tail head c s t es ∧ (s :: es.map head).Nodup := by
  classical
  change Reach tail head c s t
  by_contra hs
  let S := Finset.univ.filter (fun v => Reach tail head c v t)
  have mem (v) : v ∈ S ↔ Reach tail head c v t := by simp [S]
  have htmem : t ∈ S := (mem _).2 ⟨[],.nil t, by simp⟩
  have hcut : 0 ≤ ∑ v ∈ S, divergence tail head (fun e => (c e : ℤ)) v := by
    rw [cut_sum]
    apply Finset.sum_nonneg
    intro e _
    by_cases hh : head e ∈ S
    · by_cases hp : 0 < c e
      · have htail := (mem _).2 (reach_prepend hp ((mem _).1 hh))
        simp [hh,htail]
      · have hz : c e = 0 := by omega
        simp [hz]
    · simp [hh]; split <;> simp
  have hsum : (∑ v ∈ S, divergence tail head (fun e => (c e : ℤ)) v) < 0 := by
    apply Finset.sum_neg'
    · intro v hv
      exact others _ (fun h => hs (h ▸ (mem _).1 hv))
    · exact ⟨t,htmem,ht⟩
  omega

private theorem edge_tail_mem {tail head : E → V} {c : E → ℕ} {s t : V} {es : List E}
    (w : Walk tail head c s t es) {a : E} (ha : a ∈ es) : tail a ∈ s :: es.map head := by
  induction w with
  | nil => simp at ha
  | cons e h w ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact .tail _ (ih ha)

private theorem edge_positive {tail head : E → V} {c : E → ℕ} {s t : V} {es : List E}
    (w : Walk tail head c s t es) {a : E} (ha : a ∈ es) : 0 < c a := by
  induction w with
  | nil => simp at ha
  | cons e h w ih => rcases List.mem_cons.mp ha with rfl | ha; exact h; exact ih ha

private def unit [DecidableEq E] (es : List E) (e : E) : ℤ := if e ∈ es then 1 else 0
private def delta [DecidableEq V] (u v : V) : ℤ := if u = v then 1 else 0

private theorem div_sub [DecidableEq V] [Fintype E] (tail head : E → V) (a b : E → ℤ) (v : V) :
    divergence tail head (fun e => a e - b e) v = divergence tail head a v - divergence tail head b v := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;> simp [ht,hh]
  all_goals omega

private theorem div_unit [DecidableEq V] [DecidableEq E] [Fintype E]
    {tail head : E → V} {c : E → ℕ} {s t : V} {es : List E}
    (w : Walk tail head c s t es) (nd : (s :: es.map head).Nodup) (v : V) :
    divergence tail head (unit es) v = delta s v - delta t v := by
  induction w with
  | nil => simp [unit,divergence]
  | @cons e t es h w ih =>
    have he : e ∉ es := fun he => (List.nodup_cons.mp nd).1 (edge_tail_mem w he)
    have hu (a : E) : unit (e :: es) a - unit es a = if a = e then 1 else 0 := by
      by_cases ha : a = e <;> simp [ha,unit,he]
    have hd := div_sub tail head (unit (e :: es)) (unit es) v
    simp_rw [hu] at hd
    have one : divergence tail head (fun a => if a = e then 1 else 0) v = delta (tail e) v - delta (head e) v := by
      unfold divergence delta
      rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [one, ih (List.nodup_cons.mp nd).2] at hd
    omega

/-- Path labels are the sinks in the requested order, and the edge budgets are shared. -/
structure Packing [DecidableEq E] (tail head : E → V) (s : V) (targets : List V) (cap : E → ℕ) where
  edgeLists : List (List E)
  routes : List.Forall₂ (fun t es => Walk tail head cap s t es ∧ (s :: es.map head).Nodup) targets edgeLists
  bound (e : E) : (edgeLists.filter (fun es => decide (e ∈ es))).length ≤ cap e

private theorem Walk.mono {tail head : E → V} {c d : E → ℕ} {s t es}
    (w : Walk tail head c s t es) (h : ∀ e, c e ≤ d e) : Walk tail head d s t es := by
  induction w with
  | nil => constructor
  | cons e he _ ih => exact .cons e (Nat.lt_of_lt_of_le he (h _)) ih

/-- Prescribed multiplicities in a one-source transshipment with integer capacities. -/
def net [DecidableEq V] (s : V) (targets : List V) (v : V) : ℤ :=
  (if s = v then (targets.length : ℤ) else 0) - (targets.count v : ℤ)

/-- Remove one simple positive path at a time. Each occurrence of a sink in
`targets` receives a unit, with one common bound on the use of each edge. -/
theorem pack [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (s : V) (targets : List V) (cap : E → ℕ)
    (nonself : s ∉ targets)
    (balance : ∀ v, divergence tail head (fun e => (cap e : ℤ)) v = net s targets v) :
    Nonempty (Packing tail head s targets cap) := by
  induction targets generalizing cap with
  | nil => exact ⟨⟨[], .nil, fun e => by simp⟩⟩
  | cons t ts ih =>
    have hst : s ≠ t := fun h => nonself (by simp [h])
    have ht : divergence tail head (fun e => (cap e : ℤ)) t < 0 := by
      rw [balance]; simp [net,hst,List.count_cons]; omega
    have ho (v) (hv : v ≠ s) : divergence tail head (fun e => (cap e : ℤ)) v ≤ 0 := by
      rw [balance]; simp [net,Ne.symm hv]
    obtain ⟨es,w,nd⟩ := exists_positive_path tail head cap ht ho
    let rem := fun e => if e ∈ es then cap e - 1 else cap e
    have lift (e) : rem e ≤ cap e := by dsimp [rem]; split <;> omega
    have hrem (e) : (rem e : ℤ) = cap e - unit es e := by
      by_cases h : e ∈ es
      · have hp := edge_positive w h; simp [h,rem,unit]; omega
      · simp [h,rem,unit]
    have bal (v) : divergence tail head (fun e => (rem e : ℤ)) v = net s ts v := by
      simp_rw [hrem]
      rw [div_sub, balance, div_unit w nd]
      by_cases h₁ : s = v <;> by_cases h₂ : t = v <;> simp_all [net,delta,List.count_cons,beq_iff_eq]
      all_goals omega
    obtain ⟨P⟩ := ih rem (fun h => nonself (.tail _ h)) bal
    refine ⟨⟨es :: P.edgeLists, .cons ⟨w,nd⟩ (P.routes.imp (fun _ _ hw => ⟨hw.1.mono lift,hw.2⟩)), ?_⟩⟩
    intro e
    have hb := P.bound e
    by_cases h : e ∈ es
    · have hpos := edge_positive w h
      simp [h,rem] at hb ⊢; omega
    · simpa [rem,h] using hb

private theorem walksTo {G : Instance} {tail head : Fin G.nE → Fin G.nV} {cap : Fin G.nE → ℕ}
    (joins : ∀ e, G.Joins e (tail e) (head e)) {s t es} (w : Walk tail head cap s t es) :
    G.WalksTo s (es.map (fun e => (e,head e))) t := by
  induction w with
  | nil => rfl
  | cons e _ _ ih => exact ⟨joins e,ih⟩

private theorem stock_of_lists (G : Instance) (tail head : Fin G.nE → Fin G.nV) (cap : Fin G.nE → ℕ)
    (joins : ∀ e, G.Joins e (tail e) (head e)) (s : Fin G.nV)
    (ks : List Commodity) (ls : List (List (Fin G.nE))) (sources : ∀ k ∈ ks, G.source k = s)
    (ws : List.Forall₂ (fun t es => Walk tail head cap s t es ∧ (s :: es.map head).Nodup) (ks.map G.target) ls) :
    ∃ F : NatStock G, (∀ k, F.amount k = ks.count k) ∧
      ∀ e, F.load e = (ls.filter (fun es => decide (e ∈ es))).length := by
  induction ks generalizing ls with
  | nil => cases ws; exact ⟨[], by simp, by simp⟩
  | cons k ks ih =>
    cases ws with
    | @cons _ es _ rest first others =>
      have sk := sources k (by simp)
      let p : Route G := {
        commodity := k
        steps := es.map (fun e => (e,head e))
        walksTo := sk ▸ walksTo joins first.1
        simple := by simpa [List.map_map,sk,Function.comp_def] using first.2 }
      obtain ⟨F,hk,he⟩ := ih rest (fun k h => sources k (.tail _ h)) others
      refine ⟨(p,1) :: F, ?_, ?_⟩
      · intro j
        change (if decide (k = j) then 1 else 0) + F.amount j = _
        rw [hk]; by_cases h : k = j <;> simp [List.count_cons,h,beq_iff_eq]
        all_goals omega
      · intro e
        change (if p.uses e then 1 else 0) + F.load e = _
        rw [he]; by_cases h : e ∈ es <;>
          simp [Route.uses,p,List.map_map,Function.comp_def,List.contains_iff_mem,h]
        all_goals omega

/-- Convert a signed integral one-source flow into an actual routing stock.
Repeated commodity labels specify the integer quota of each route type. -/
theorem stock_of_signed (G : Instance) (s : Fin G.nV) (ks : List Commodity) (f : Fin G.nE → ℤ)
    (sources : ∀ k ∈ ks, G.source k = s) (sinks : s ∉ ks.map G.target)
    (balance : ∀ v, divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) f v = net s (ks.map G.target) v) :
    ∃ F : NatStock G, (∀ k, F.amount k = ks.count k) ∧ ∀ e, F.load e ≤ (f e).natAbs := by
  let tail e := if 0 ≤ f e then (G.edge e).1 else (G.edge e).2
  let head e := if 0 ≤ f e then (G.edge e).2 else (G.edge e).1
  let cap e := (f e).natAbs
  have bal (v) : divergence tail head (fun e => (cap e : ℤ)) v = net s (ks.map G.target) v := by
    rw [← balance]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hp : 0 ≤ f e <;> by_cases hu : (G.edge e).1 = v <;> by_cases hv : (G.edge e).2 = v <;>
      simp [tail,head,cap,hp,hu,hv,Int.natCast_natAbs,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
  obtain ⟨P⟩ := pack tail head s (ks.map G.target) cap sinks bal
  have joins (e) : G.Joins e (tail e) (head e) := by
    by_cases h : 0 ≤ f e <;> simp [Instance.Joins,tail,head,h]
  obtain ⟨F,ha,he⟩ := stock_of_lists G tail head cap joins s ks P.edgeLists sources P.routes
  exact ⟨F,ha,fun e => (he _).le.trans (P.bound e)⟩

/-- Quotas on pairs 12, 01 and 02, respectively, of the given triangle. -/
def triangleQuota (side : Bool) (p q u : ℕ) (k : Commodity) : ℕ :=
  if k.side = side then match k.pair with | .p12 => p | .p01 => q | .p02 => u else 0

/-- Decompose the single flow 1→2 and fan 0→{1,2} into a stock whose routes
have the prescribed three terminal pairs, even when some quotas vanish. -/
theorem singleAndFanStocks (G : Instance) (side : Bool) (p q u : ℕ) (f g : Fin G.nE → ℤ)
    (df : ∀ v, divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) f v =
      pairBalance (G.terminal side 1) (G.terminal side 2) p v)
    (dg : ∀ v, divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) g v =
      pairBalance (G.terminal side 0) (G.terminal side 1) q v +
      pairBalance (G.terminal side 0) (G.terminal side 2) u v) :
    ∃ F : NatStock G, (∀ k, F.amount k = triangleQuota side p q u k) ∧
      ∀ e, F.load e ≤ (f e).natAbs + (g e).natAbs := by
  let k12 : Commodity := ⟨side,.p12⟩
  let k01 : Commodity := ⟨side,.p01⟩
  let k02 : Commodity := ⟨side,.p02⟩
  let single := List.replicate p k12
  let fan := List.replicate q k01 ++ List.replicate u k02
  let T := G.terminal side
  have distinct {i j : Fin 3} (h : i ≠ j) : T i ≠ T j := fun he => h (G.terminal_injective he).2
  have neq01 := distinct (show (0 : Fin 3) ≠ 1 by decide)
  have neq02 := distinct (show (0 : Fin 3) ≠ 2 by decide)
  have neq12 := distinct (show (1 : Fin 3) ≠ 2 by decide)
  have starget : single.map G.target = List.replicate p (T 2) := by simp [single,k12,T,Instance.target,Pair.right]
  have ftarget : fan.map G.target = List.replicate q (T 1) ++ List.replicate u (T 2) := by
    simp [fan,k01,k02,T,Instance.target,Pair.right]
  obtain ⟨F,fa,fl⟩ := stock_of_signed G (T 1) single f (by
    intro k h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl) (by
    rw [starget]; simp [List.mem_replicate,neq12]) (by
    intro v; rw [df,starget]; change pairBalance (T 1) (T 2) p v = _
    by_cases h₁ : T 1 = v <;> by_cases h₂ : T 2 = v <;>
      simp [net,pairBalance,List.count_replicate,h₁,h₂])
  obtain ⟨H,ha,hl⟩ := stock_of_signed G (T 0) fan g (by
    intro k h; rcases List.mem_append.mp h with h | h <;> obtain ⟨_,rfl⟩ := List.mem_replicate.mp h <;> rfl) (by
    rw [ftarget]; simp [List.mem_replicate,neq01,neq02]) (by
    intro v; rw [dg,ftarget]; change pairBalance (T 0) (T 1) q v + pairBalance (T 0) (T 2) u v = _
    by_cases h₀ : T 0 = v <;> by_cases h₁ : T 1 = v <;> by_cases h₂ : T 2 = v <;>
      simp [net,pairBalance,List.count_replicate,h₀,h₁,h₂]
    all_goals omega)
  refine ⟨F ++ H,?_, fun e => by rw [NatStock.load_append]; exact Nat.add_le_add (fl e) (hl e)⟩
  rintro ⟨b,j⟩
  rw [NatStock.amount_append,fa,ha]
  cases j <;> by_cases hb : b = side <;>
    simp [single,fan,k12,k01,k02,triangleQuota,List.count_replicate,hb,Ne.symm]

end Paths
end Multiflow.ThreeTerminal
