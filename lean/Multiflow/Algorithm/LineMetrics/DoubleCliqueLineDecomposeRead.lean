import Multiflow.Algorithm.Certificates.AlgorithmFlowPeel
import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposition
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Read a signed integral transshipment as multiplicities on physical terminal
routes. Terminal imbalances are free: each extraction removes the entire minimum
edge flow on a path. Thus at least one physical edge disappears every round. -/
namespace Multiflow.DoubleClique.LineFlow

open ThreeTerminal ThreeTerminal.Paths AlgorithmFlow GeneratorAssembly RawPaths
open private surplus_path div_total divergence_price endpoints_of_nil from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposition
open private dot endpointSum endpoint_le from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow

variable {n m : ℕ} {G : Network n m}

private abbrev Imbalance (tail head : E G → V G) (c : E G → ℕ) (v : V G) :=
  divergence tail head (fun e => (c e : ℤ)) v

structure SupportPath (G : Network n m) (tail head : E G → V G) (c : E G → ℕ) where
  src : Terminal n m
  dst : Terminal n m
  distinct : src ≠ dst
  path : Simple tail head c (G.terminal src) (G.terminal dst)

private def candidate (G : Network n m) (tail head : E G → V G) (c : E G → ℕ)
    (q : Terminal n m × Terminal n m) : Option (SupportPath G tail head c) :=
  if h : q.1 = q.2 then none else
    match search tail head c (G.terminal q.1) (G.terminal q.2) (List.finRange G.nE)
        (by simp [List.finRange]) with
    | .found path => some ⟨q.1,q.2,h,path⟩
    | .blocked _ => none

private def terminals (n m : ℕ) : List (Terminal n m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

private def findPath (G : Network n m) (tail head : E G → V G) (c : E G → ℕ) :=
  ((terminals n m).product (terminals n m)).findSome? (candidate G tail head c)

private theorem flat_of_none (tail head : E G → V G) (c : E G → ℕ)
    (ord : ∀ v, (∀ t, v ≠ G.terminal t) → Imbalance tail head c v = 0)
    (none : findPath G tail head c = .none) : ∀ v, Imbalance tail head c v = 0 := by
  classical
  by_contra nonflat
  obtain ⟨t,neg⟩ : ∃ t, Imbalance tail head c t < 0 := by
    by_contra! all
    obtain ⟨v,hv⟩ := Classical.not_forall.mp nonflat
    have pos := Finset.sum_pos' (fun a (_ : a ∈ Finset.univ) => all a)
      ⟨v,Finset.mem_univ _,lt_of_le_of_ne (all v) (Ne.symm hv)⟩
    exact (ne_of_gt pos) (div_total tail head c)
  obtain ⟨s,pos,es,walk,_⟩ := surplus_path tail head c t neg
  have endpoint (v) (nz : Imbalance tail head c v ≠ 0) : ∃ r, G.terminal r = v := by
    by_contra! bad
    exact nz (ord _ (fun a => (bad a).symm))
  obtain ⟨a,rfl⟩ := endpoint s pos.ne'
  obtain ⟨b,rfl⟩ := endpoint t neg.ne
  have ne : a ≠ b := by intro eq; subst b; exact (not_lt_of_ge pos.le) neg
  have all (r : Terminal n m) : r ∈ terminals n m := by cases r <;> simp [terminals,List.finRange]
  have miss := List.findSome?_eq_none_iff.mp none (a,b) (List.mem_product.mpr ⟨all _,all _⟩)
  unfold candidate at miss
  simp only [dif_neg ne] at miss
  split at miss
  · contradiction
  · rename_i closed _
    exact closed ⟨es,walk⟩

/-- A backend certifies either a physical terminal path or zero imbalance.
Only operations used in finding the path are charged against `limit`. -/
structure SupportFinder (G : Network n m) (limit : ℕ) where
  /-- A backend can materialize residual capacities for constant-time reads. -/
  subtract (c : E G → ℕ) (es : List (E G)) (z : ℕ) : E G → ℕ
  subtract_eq (c : E G → ℕ) (es : List (E G)) (z : ℕ) (e : E G) :
    subtract c es z e = if e ∈ es then c e-z else c e
  run (tail head : E G → V G) (c : E G → ℕ)
      (ordinary : ∀ v, (∀ t, v ≠ G.terminal t) → divergence tail head (fun e => (c e : ℤ)) v = 0) :
    {r : Option (SupportPath G tail head c) × ℕ //
      (r.1 = none → ∀ v, divergence tail head (fun e => (c e : ℤ)) v = 0) ∧ r.2 ≤ limit}

/-- The legacy entry retains its order of candidate terminal pairs. Its
counter is unused; only the separate optimized backend charges searches. -/
private def orderedFinder (G : Network n m) : SupportFinder G 0 where
  subtract c es z e := if e ∈ es then c e-z else c e
  subtract_eq _ _ _ _ := rfl
  run tail head c ord := ⟨(findPath G tail head c,0),flat_of_none tail head c ord,Nat.le_refl _⟩

private def minimum (c : E G → ℕ) (es : List (E G)) (ne : es ≠ []) :
    {z : ℕ // (∃ e ∈ es, c e = z) ∧ ∀ e ∈ es, z ≤ c e} := by
  match h : (es.map c).min? with
  | none => exact False.elim (ne (List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp h)))
  | some z =>
    obtain ⟨mem,low⟩ := (List.min?_eq_some_iff Nat.le_refl min_choice (fun _ _ _ => le_min_iff)).mp h
    exact ⟨z,List.mem_map.mp mem,fun e he => low _ (List.mem_map_of_mem he)⟩

private theorem physical {tail head : E G → V G} (joins : ∀ e, G.Joins e (tail e) (head e))
    {c : E G → ℕ} {s t es} (w : Walk tail head c s t es) :
    G.WalksTo s (es.map fun e => (e,head e)) t := by
  induction w with
  | nil => rfl
  | cons e _ _ ih => exact ⟨joins e,ih⟩

open private FirstTerminal Clear finish_mem from Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts
open private cut_walk from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-- Recover the directed walk on a prefix of the physical step list. -/
private theorem prefixWalk {tail head : E G → V G} {c : E G → ℕ} {s t v es}
    (w : Walk tail head c s t es) (xs rest : List (E G × V G))
    (eq : es.map (fun e => (e,head e)) = xs ++ rest) (go : G.WalksTo s xs v) :
    Walk tail head c s v (xs.map Prod.fst) := by
  induction xs generalizing s es with
  | nil => change s = v at go; subst v; exact .nil _
  | cons k ks ih =>
    cases w with
    | nil => simp at eq
    | cons e live w =>
      obtain ⟨rfl,heq⟩ := List.cons.inj eq
      exact .cons e live (ih w heq go.2)

private structure Proper (G : Network n m) (tail head : E G → V G) (c : E G → ℕ) where
  route : Route G
  path : Walk tail head c (G.terminal route.src) (G.terminal route.dst) (route.steps.map Prod.fst)
  arrivals : (route.steps.map Prod.fst).map head = route.steps.map Prod.snd

/-- One lookup per visited vertex, against a table shared by all path
extractions on this signed coordinate flow. -/
private def cachedFirst (cache : Vector (Option (Terminal n m)) G.nV)
    (ok : cache = OptimizedPricing.SparseNewton.Prepared.owners G) :
    (xs : List (E G × V G)) → FirstTerminal G xs
  | [] => .missing (by simp [Clear])
  | (e,v)::tail =>
    match atVertex : cache[v.val] with
    | some t =>
      have root := (OptimizedPricing.SparseNewton.Prepared.owner_some G v t).mp (ok ▸ atVertex)
      .hit [] e t tail (by simp [root]) (by simp [Clear])
    | none =>
      have ordinary (t : Terminal n m) : v ≠ G.terminal t := fun eq =>
        (OptimizedPricing.SparseNewton.Prepared.owner_none G v).mp (ok ▸ atVertex) ⟨t,eq.symm⟩
      have add {ys : List (E G × V G)} (clear : Clear ys) : Clear ((e,v)::ys) := by
        intro w mem t
        rcases List.mem_cons.mp mem with rfl|later
        · exact ordinary t
        · exact clear _ later t
      match cachedFirst cache ok tail with
      | .missing clear => .missing (add clear)
      | .hit pre edge dst rest split clear =>
        .hit ((e,v)::pre) edge dst rest (congrArg ((e,v)::·) split) (add clear)

/-- Stop at the very first subsequent terminal. The resulting segment is itself
a proper route, and its own bottleneck is attained by an edge of that route. -/
private def firstRoute (cache : Vector (Option (Terminal n m)) G.nV)
    (cached : cache = OptimizedPricing.SparseNewton.Prepared.owners G) (tail head : E G → V G) (joins : ∀ e, G.Joins e (tail e) (head e))
    {c : E G → ℕ} (q : SupportPath G tail head c) : Proper G tail head c := by
  let xs := q.path.edges.map (fun e => (e,head e))
  have walk : G.WalksTo (G.terminal q.src) xs (G.terminal q.dst) := physical joins q.path.walk
  have nd : (G.terminal q.src :: xs.map Prod.snd).Nodup := by
    simpa only [xs,List.map_map,Function.comp_def] using q.path.simple
  match cachedFirst cache cached xs with
  | .missing clear =>
    have ne : xs ≠ [] := by
      intro h
      rw [h] at walk
      exact q.distinct (G.terminal_injective walk)
    exact False.elim (clear _ (finish_mem xs walk ne) q.dst rfl)
  | .hit pre e dst rest split clear =>
    let seg := pre ++ [(e,G.terminal dst)]
    have eq : xs = seg ++ rest := by simpa [seg,List.append_assoc] using split
    have prev := cut_walk pre (split ▸ walk)
    have sub : seg.Sublist xs := eq ▸ List.sublist_append_left _ _
    have simple := nd.sublist ((sub.map Prod.snd).cons₂ (G.terminal q.src))
    have diff : q.src ≠ dst := by
      intro same
      exact (List.nodup_cons.mp simple).1 (by simp [seg,same])
    let r : Route G := ⟨q.src,dst,diff,seg,prev.1,simple,by
      simpa only [seg,List.map_append,List.map_cons,List.map_nil,List.dropLast_concat] using clear⟩
    refine ⟨r,prefixWalk q.path.walk seg rest eq prev.1,?_⟩
    change (seg.map Prod.fst).map head = seg.map Prod.snd
    rw [List.map_map]
    apply List.map_congr_left
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub.subset hz)
    rfl

private structure DirectedResult (G : Network n m) (limit : ℕ) (tail head : E G → V G) (c : E G → ℕ) where
  rows : Counts G
  load_le : ∀ e, loadUnits rows e ≤ c e
  price_eq : ∀ p : V G → ℝ, -(∑ v, p v * (Imbalance tail head c v : ℝ)) = endpointSum p (interpret 1 rows)
  size : rows.length ≤ (active c).card
  positive : ∀ x ∈ rows, 0 < x.2
  searchOps : ℕ
  search_cost : searchOps ≤ (rows.length+1)*limit

private def directed {limit : ℕ} (finder : SupportFinder G limit)
    (cache : Vector (Option (Terminal n m)) G.nV)
    (cached : cache = OptimizedPricing.SparseNewton.Prepared.owners G) (tail head : E G → V G) (joins : ∀ e, G.Joins e (tail e) (head e))
    (c : E G → ℕ) (ord : ∀ v, (∀ t, v ≠ G.terminal t) → Imbalance tail head c v = 0) :
    DirectedResult G limit tail head c := by
  let search := finder.run tail head c ord
  match pick : search.val.1 with
  | none =>
    have flat := search.property.1 pick
    exact ⟨[],by simp [loadUnits],by simp [flat,endpointSum,interpret],by simp,by simp,
      search.val.2,by simpa using search.property.2⟩
  | some hit =>
    let q := firstRoute cache cached tail head joins hit
    let es := q.route.steps.map Prod.fst
    have nonempty : es ≠ [] := by
      intro empty
      change q.route.steps.map Prod.fst = [] at empty
      exact q.route.distinct (G.terminal_injective (endpoints_of_nil (empty ▸ q.path)))
    let z := (minimum c es nonempty).val
    obtain ⟨tight,fit⟩ := (minimum c es nonempty).property
    change ∀ e ∈ es, z ≤ c e at fit
    let rem := finder.subtract c es z
    have rem_eq (e : E G) : rem e = if e ∈ es then c e-z else c e := finder.subtract_eq c es z e
    have drop : (active rem).card < (active c).card := by
      obtain ⟨e,hit,eq⟩ := tight
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨e,?_,?_⟩
      · intro a ha
        simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
        rw [rem_eq] at ha
        split at ha <;> omega
      · simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and] using edge_pos q.path e hit
      · change ¬ e ∈ Finset.univ.filter (fun a => 0 < rem a)
        change c e = z at eq
        simp [rem_eq,hit,eq]
    have balance (v) : Imbalance tail head c v = Imbalance tail head rem v +
        netValue (G.terminal q.route.src) (G.terminal q.route.dst) z v := by
      have addBack (e : E G) : (rem e : ℤ) + (if e ∈ es then (z : ℤ) else 0) = (c e : ℤ) := by
        by_cases he : e ∈ es
        · simp [rem_eq,he,Int.natCast_sub (fit e he)]
        · simp [rem_eq,he]
      have h := div_add tail head (fun e => (rem e : ℤ)) (fun e => if e ∈ es then (z : ℤ) else 0) v
      simp_rw [addBack] at h
      have nd : (G.terminal q.route.src :: es.map head).Nodup := by
        rw [show es.map head = _ from q.arrivals]; exact q.route.simple
      rwa [div_path q.path nd] at h
    have ord' (v) (o : ∀ t, v ≠ G.terminal t) : Imbalance tail head rem v = 0 := by
      have eq := balance v
      simpa only [ord v o,netValue,if_neg (o q.route.src).symm,if_neg (o q.route.dst).symm,sub_self,add_zero] using eq.symm
    let rest := directed finder cache cached tail head joins rem ord'
    refine ⟨(q.route,z) :: rest.rows,?_,?_,?_,?_,search.val.2+rest.searchOps,?_⟩
    · intro e
      have sub := rest.load_le e
      change (if q.route.uses e then z else 0) + loadUnits rest.rows e ≤ c e
      rw [rem_eq] at sub
      by_cases he : e ∈ es
      · have hu : q.route.uses e = true := List.contains_iff_mem.mpr he
        simp only [hu,if_true]
        rw [if_pos he] at sub
        exact (Nat.add_le_add_left sub z).trans_eq (Nat.add_sub_of_le (fit e he))
      · have unused : q.route.uses e ≠ true := fun h => he (List.contains_iff_mem.mp h)
        simpa only [if_neg unused,zero_add,if_neg he] using sub
    · intro p
      have price := rest.price_eq p
      rw [show endpointSum p (interpret 1 ((q.route,z) :: rest.rows)) =
          (p (G.terminal q.route.dst) - p (G.terminal q.route.src)) * z +
          endpointSum p (interpret 1 rest.rows) by simp [endpointSum,interpret],← price]
      simp_rw [balance]
      simp only [Int.cast_add]
      simp only [mul_add,Finset.sum_add_distrib]
      have telescopes : (∑ v, p v * (netValue (G.terminal q.route.src) (G.terminal q.route.dst) z v : ℝ)) =
          (p (G.terminal q.route.src) - p (G.terminal q.route.dst)) * z := by
        simp [netValue,mul_sub,Finset.sum_sub_distrib,mul_ite,sub_mul]
      rw [telescopes]
      linarith
    · exact Nat.succ_le_of_lt (lt_of_le_of_lt rest.size drop)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · obtain ⟨e,he,eq⟩ := tight
        change c e = z at eq
        exact (edge_pos q.path e he).trans_eq eq
      · exact rest.positive x later
    · have total := Nat.add_le_add search.property.2 rest.search_cost
      simpa only [List.length_cons, Nat.add_mul, one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using total
termination_by (active c).card
decreasing_by all_goals exact drop

/-- Counts produced by this peeling run. The counter accumulates the backend
work on every residual graph, including its final flat answer. -/
structure SignedPeeling (G : Network n m) (j : E G → ℤ) (limit : ℕ) where
  val : Counts G
  property : (∀ e, load (interpret 1 val) e ≤ |(j e:ℝ)|) ∧
    (∀ p : V G → ℝ, (∑ e, gradient G p e * (j e:ℝ)) =
      ((interpret 1 val).map fun x => (p (G.terminal x.1.dst)-p (G.terminal x.1.src))*x.2).sum) ∧
    val.length ≤ G.nE ∧ (∀ x ∈ val, 0 < x.2)
  searchOps : ℕ
  search_cost : searchOps ≤ (val.length+1)*limit

def peelWith {limit : ℕ} (G : Network n m) (finder : SupportFinder G limit) (j : E G → ℤ)
    (h : Conserved G (fun e => (j e:ℝ))) : SignedPeeling G j limit := by
  let orient := Vector.ofFn fun e : E G =>
    let z := j e
    let uv := G.edge e
    (if 0 ≤ z then uv else uv.swap, z.natAbs)
  let tail (e : E G) := orient[e.val].1.1
  let head (e : E G) := orient[e.val].1.2
  let c (e : E G) := orient[e.val].2
  have sign (p : V G → ℝ) : (∑ e, gradient G p e * (j e : ℝ)) =
      -(∑ v, p v * (Imbalance tail head c v : ℝ)) := by
    rw [divergence_price]
    apply Finset.sum_congr rfl
    intro e _
    by_cases pos : 0 ≤ j e
    · have nn : 0 ≤ (j e : ℝ) := by exact_mod_cast pos
      simp [tail,head,c,orient,pos,gradient,Int.cast_natAbs,abs_of_nonneg nn]
    · have neg : (j e : ℝ) < 0 := by exact_mod_cast lt_of_not_ge pos
      simp [tail,head,c,orient,pos,gradient,Int.cast_natAbs,abs_of_neg neg]
      ring
  have ord (v : V G) (o : ∀ t, v ≠ G.terminal t) : Imbalance tail head c v = 0 := by
    have zero := h v o
    unfold dot at zero
    rw [sign] at zero
    simpa [ite_mul] using zero
  have joins (e : E G) : G.Joins e (tail e) (head e) := by
    by_cases pos : 0 ≤ j e <;> simp [Network.Joins,tail,head,orient,pos]
  let cache := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  let d := directed finder cache.value rfl tail head joins c ord
  refine ⟨d.rows,⟨fun e => ?_,fun p => (sign p).trans (d.price_eq p),d.size.trans ?_,d.positive⟩,
    d.searchOps,d.search_cost⟩
  · rw [load_interpret,Nat.cast_one,div_one]
    simpa only [c,orient,Vector.getElem_ofFn,Int.cast_natAbs,Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr (d.load_le e)
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin G.nE)

/-- Construct integer path counts with physical loads bounded by the given
signed flow. The metric objective of the result dominates the arc objective. -/
def decomposeCounts (G : Network n m) (j : E G → ℤ) (h : Conserved G (fun e => (j e:ℝ))) :
    {L : Counts G // (∀ e, load (interpret 1 L) e ≤ |(j e:ℝ)|) ∧
      ∀ p : V G → ℝ, MetricPotential G p →
        (∑ e, gradient G p e * (j e : ℝ)) ≤ value (interpret 1 L)} :=
  let d := peelWith G (orderedFinder G) j h
  ⟨d.val,d.property.1,fun p met => (d.property.2.1 p).le.trans
    (endpoint_le p met _ (nonneg_interpret 1 _))⟩

/-- Every potential sees exactly the same terminal imbalances. -/
theorem decomposeCounts_endpoints (G : Network n m) (j : E G → ℤ)
    (h : Conserved G (fun e => (j e:ℝ))) (p : V G → ℝ) :
    (∑ e, gradient G p e * (j e : ℝ)) =
      ((interpret 1 (decomposeCounts G j h).val).map fun x =>
        (p (G.terminal x.1.dst) - p (G.terminal x.1.src)) * x.2).sum :=
  (peelWith G (orderedFinder G) j h).property.2.1 p

theorem decomposeCounts_length_le_edges (G : Network n m) (j : E G → ℤ)
    (h : Conserved G (fun e => (j e:ℝ))) : (decomposeCounts G j h).val.length ≤ G.nE :=
  (peelWith G (orderedFinder G) j h).property.2.2.1

theorem decomposeCounts_positive (G : Network n m) (j : E G → ℤ)
    (h : Conserved G (fun e => (j e:ℝ))) : ∀ x ∈ (decomposeCounts G j h).val, 0 < x.2 :=
  (peelWith G (orderedFinder G) j h).property.2.2.2

theorem decomposeCounts_length (G : Network n m) (j : E G → ℤ)
    (h : Conserved G (fun e => (j e:ℝ))) : (decomposeCounts G j h).val.length ≤ G.nE * G.nV := by
  apply (decomposeCounts_length_le_edges G j h).trans
  by_cases e : 0 < G.nE
  · have vertex := (G.edge ⟨0,e⟩).1.isLt
    simpa using Nat.mul_le_mul_left G.nE (show 1 ≤ G.nV by omega)
  · simp [Nat.eq_zero_of_not_pos e]

end Multiflow.DoubleClique.LineFlow
