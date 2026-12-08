import Multiflow.Complexity.Recursion.DoubleCliqueSimpleRouteEnumeration
import Multiflow.Optimization.Rounding.DoubleCliqueGridEncoding

/-! A finite search for grid flows on physical paths. At each branch both
residual edge capacities and the unfilled reward must stay nonnegative.
Only positive multiplicities are explored. The number of levels is bounded
by the target reward in grid units. -/
namespace Multiflow.DoubleClique.BoundedGridSearch
open GeneratorAssembly Island.EdgePriceQuery RawPaths
variable {n m k : ℕ} {G : Network n m}

private def gain (z : Route G × ℕ) := dist z.1.src z.1.dst * z.2
private def use (z : Route G × ℕ) (e : Fin G.nE) : ℕ := if z.1.uses e then z.2 else 0

private theorem gain_cons (z : Route G × ℕ) (ps : Counts G) :
    rewardUnits (z :: ps) = gain z + rewardUnits ps := rfl
private theorem use_cons (z : Route G × ℕ) (ps : Counts G) (e : Fin G.nE) :
    loadUnits (z :: ps) e = use z e + loadUnits ps e := rfl

private theorem dist_pos {s t : Terminal n m} (h : s ≠ t) : 0 < dist s t := by
  cases s <;> cases t <;> simp_all [dist]

private theorem weight_gain (z : Route G × ℕ) : z.2 ≤ gain z :=
  Nat.le_mul_of_pos_left _ (dist_pos z.1.distinct)

private theorem weight_le {z : Route G × ℕ} {ps : Counts G} (h : z ∈ ps) :
    z.2 ≤ rewardUnits ps := by
  induction ps with
  | nil => simp at h
  | cons a as ih =>
    rw [gain_cons]
    rcases List.mem_cons.mp h with rfl | later
    · exact (weight_gain _).trans (Nat.le_add_right _ _)
    · exact (ih later).trans (Nat.le_add_left _ _)

private theorem length_le (ps : Counts G) (h : ∀ z ∈ ps, 0 < z.2) :
    ps.length ≤ rewardUnits ps := by
  induction ps with
  | nil => rfl
  | cons z zs ih =>
    have w := h z List.mem_cons_self
    have a := weight_gain z
    have b := ih (fun t mem => h t (List.mem_cons_of_mem z mem))
    rw [List.length_cons, gain_cons]
    omega

structure Parcel (G : Network n m) (cap : Fin G.nE → ℕ) (target : ℕ) where
  rows : Counts G
  fits : ∀ e, loadUnits rows e ≤ cap e
  reward : rewardUnits rows = target

private def empty (cap : Fin G.nE → ℕ) {t : ℕ} (h : t = 0) : Parcel G cap t :=
  ⟨[],fun _ => Nat.zero_le _,h.symm⟩

private def extend {cap : Fin G.nE → ℕ} {t : ℕ} (z : Route G × ℕ)
    (h : gain z ≤ t ∧ ∀ e, use z e ≤ cap e)
    (tail : Parcel G (fun e => cap e - use z e) (t - gain z)) : Parcel G cap t :=
  ⟨z :: tail.rows, fun e => by
    rw [use_cons]
    have f := tail.fits e
    have b := h.2 e
    omega, by rw [gain_cons,tail.reward]; have := h.1; omega⟩

/-- At a branch, keep the suffix beginning with the chosen row. This permits
repeated rows but avoids searching their permutations. -/
private def suffixes {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: xs => (a,a :: xs) :: suffixes xs

private theorem firstAvailable {α : Type} (pool xs : List α) (ne : xs ≠ [])
    (avail : ∀ x ∈ xs, x ∈ pool) : ∃ a tail rest, (a,tail) ∈ suffixes pool ∧
      xs.Perm (a :: rest) ∧ ∀ x ∈ rest, x ∈ tail := by
  classical
  induction pool with
  | nil =>
    cases xs with
    | nil => exact (ne rfl).elim
    | cons a as => exact (List.not_mem_nil (avail a List.mem_cons_self)).elim
  | cons a as ih =>
    by_cases h : a ∈ xs
    · exact ⟨a,a :: as,xs.erase a,List.mem_cons_self,List.perm_cons_erase h,
        fun x hx => avail x (List.mem_of_mem_erase hx)⟩
    · obtain ⟨z,tail,rest,mem,perm,ok⟩ := ih (fun x hx => by
        rcases List.mem_cons.mp (avail x hx) with rfl | later
        · exact (h hx).elim
        · exact later)
      exact ⟨z,tail,rest,List.mem_cons_of_mem _ mem,perm,ok⟩

private def run : (fuel : ℕ) → Counts G → (b : Fin G.nE → ℕ) → (t : ℕ) → Option (Parcel G b t)
  | 0, _, b, t => if h : t = 0 then some (empty b h) else none
  | f+1, pool, b, t => if h : t = 0 then some (empty b h) else
      (suffixes pool).findSome? fun z => if pass : gain z.1 ≤ t ∧ ∀ e, use z.1 e ≤ b e then
        (run f z.2 (fun e => b e - use z.1 e) (t - gain z.1)).map (extend z.1 pass)
      else none

private theorem complete (pool : Counts G) (fuel : ℕ) (b : Fin G.nE → ℕ) (t : ℕ)
    (ps : Counts G) (len : ps.length ≤ fuel) (mem : ∀ z ∈ ps, z ∈ pool)
    (fits : ∀ e, loadUnits ps e ≤ b e) (reward : rewardUnits ps = t) :
    (run fuel pool b t).isSome := by
  induction fuel generalizing pool b t ps with
  | zero =>
    have nil : ps = [] := List.length_eq_zero_iff.mp (by omega)
    subst ps
    change 0 = t at reward
    simp [run,reward.symm]
  | succ f ih =>
    by_cases stop : t = 0
    · simp [run,stop]
    have ne : ps ≠ [] := by rintro rfl; exact stop reward.symm
    obtain ⟨z,tail,zs,head,perm,avail⟩ := firstAvailable pool ps ne mem
    have len' := perm.length_eq ▸ len
    have gainEq : rewardUnits (z :: zs) = t := (perm.map gain).sum_eq.symm.trans reward
    have fit (e : Fin G.nE) : loadUnits (z :: zs) e ≤ b e :=
      ((perm.map (fun q => use q e)).sum_eq.symm.le).trans (fits e)
    have spend : gain z ≤ t ∧ ∀ e, use z e ≤ b e := by
      constructor
      · rw [gain_cons] at gainEq; omega
      · intro e; have := fit e; rw [use_cons] at this; omega
    simp only [run,dif_neg stop,List.findSome?_isSome_iff]
    refine ⟨(z,tail), head, ?_⟩
    simp only [dif_pos spend, Option.isSome_map']
    apply ih _ _ _ zs (by simpa using len') avail
    · intro e; have := fit e; rw [use_cons] at this; omega
    · rw [gain_cons] at gainEq; omega

private def limit (cap : Fin G.nE → ℕ) (bound : ℕ) : List (Fin G.nE × Fin G.nV) → ℕ
  | [] => bound
  | s :: ss => min (cap s.1) (limit cap bound ss)

private theorem le_limit (cap : Fin G.nE → ℕ) (bound w : ℕ) (ss : List (Fin G.nE × Fin G.nV))
    (hw : w ≤ bound) (hc : ∀ s ∈ ss, w ≤ cap s.1) : w ≤ limit cap bound ss := by
  induction ss with
  | nil => exact hw
  | cons s rest ih =>
    exact le_min (hc s List.mem_cons_self) (ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)))

private theorem singleUse {z : Route G × ℕ} {ps : Counts G} (hz : z ∈ ps) (e : Fin G.nE) :
    use z e ≤ loadUnits ps e := by
  induction ps with
  | nil => simp at hz
  | cons a as ih =>
    rw [use_cons]
    rcases List.mem_cons.mp hz with rfl | later
    · exact Nat.le_add_right _ _
    · exact (ih later).trans (Nat.le_add_left _ _)

private def options (G : Network n m) (cap : Fin G.nE → ℕ) (bound : ℕ) : Counts G :=
  (SimpleRouteEnumeration.routes G).flatMap fun p =>
    (List.range (limit cap bound p.steps)).reverse.map fun j => (p, j+1)

private theorem mem_options (bound : ℕ) (cap : Fin G.nE → ℕ) (z : Route G × ℕ)
    (pos : 0 < z.2) (le : z.2 ≤ bound) (fits : ∀ e, use z e ≤ cap e) :
    z ∈ options G cap bound := by
  have within := le_limit cap bound z.2 z.1.steps le (by
    intro s hs
    have uses : z.1.uses s.1 := by
      simpa only [Route.uses, List.contains_iff_mem] using
        (List.mem_map_of_mem (f := Prod.fst) hs)
    simpa [use, uses] using fits s.1)
  refine List.mem_flatMap.mpr ⟨z.1, SimpleRouteEnumeration.mem_routes G z.1, ?_⟩
  refine List.mem_map.mpr ⟨z.2-1, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
  exact Prod.ext rfl (by dsimp; omega)

/-- Gain and load on every original edge determine the effect of a row on
all future states. In particular the two orientations have the same effect. -/
private def key (z : Route G × ℕ) := (gain z, List.ofFn (use z))

private def representatives {α β : Type} [BEq α] : List (α × β) → List (α × β)
  | [] => []
  | p :: ps =>
    let tail := representatives ps
    if tail.any (fun r => p.1 == r.1) then tail else p :: tail

private theorem keep_spec {α β : Type} [BEq α] [LawfulBEq α] (xs : List (α × β)) :
    (representatives xs).Sublist xs ∧
    ∀ z ∈ xs, ∃ r ∈ representatives xs, z.1 = r.1 := by
  induction xs with
  | nil => exact ⟨List.Sublist.slnil, by simp⟩
  | cons z zs ih =>
    simp only [representatives]
    split
    · rename_i found
      obtain ⟨r,hr,eq⟩ := List.any_eq_true.mp found
      refine ⟨ih.1.cons _, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | later
      · exact ⟨r,hr,beq_iff_eq.mp eq⟩
      · exact ih.2 _ later
    · refine ⟨ih.1.cons₂ _, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | later
      · exact ⟨_,List.mem_cons_self,rfl⟩
      · obtain ⟨r,hr,eq⟩ := ih.2 q later
        exact ⟨r,List.mem_cons_of_mem _ hr,eq⟩

private def compact (xs : Counts G) : Counts G :=
  (representatives (xs.map (fun z => (key z,z)))).map Prod.snd

private theorem representative {xs : Counts G} {z : Route G × ℕ} (h : z ∈ xs) :
    ∃ r ∈ compact xs, gain z = gain r ∧ ∀ e, use z e = use r e := by
  let tags := xs.map (fun a => (key a,a))
  have cert := keep_spec tags
  obtain ⟨⟨sig,r⟩,mem,eq⟩ := cert.2 (key z,z) (List.mem_map_of_mem h)
  have original := cert.1.subset mem
  obtain ⟨q,_,hq⟩ := List.mem_map.mp original
  have first : key q = sig := congrArg Prod.fst hq
  have second : q = r := congrArg Prod.snd hq
  have same : key z = key r := by simpa only [second] using eq.trans first.symm
  exact ⟨r,List.mem_map_of_mem (f:=Prod.snd) mem,congrArg Prod.fst same,fun e =>
    congrFun (List.ofFn_injective (congrArg Prod.snd same)) e⟩

private theorem remap (xs ps : Counts G) (all : ∀ z ∈ ps, z ∈ xs) :
    ∃ qs : Counts G, qs.length = ps.length ∧ (∀ q ∈ qs, q ∈ compact xs) ∧
      (∀ e, loadUnits qs e = loadUnits ps e) ∧ rewardUnits qs = rewardUnits ps := by
  induction ps with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl,rfl⟩
  | cons z ps ih =>
    obtain ⟨r,keep,g,u⟩ := representative (all z List.mem_cons_self)
    obtain ⟨rs,l,mem,f,v⟩ := ih (fun q h => all q (List.mem_cons_of_mem _ h))
    exact ⟨r :: rs,by simp [l],fun q h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ keep) (mem q),
      fun e => by simp only [use_cons,u e,f e], by simp only [gain_cons,g,v]⟩

private theorem compact_length (xs : Counts G) : (compact xs).length ≤ xs.length := by
  simpa [compact] using (keep_spec (xs.map (fun z => (key z,z)))).1.length_le

private theorem witness (hk : 0 < k) (c : Fin G.nE → ℕ) (doubled : ℕ)
    (attains : ∀ F, Optimal G c F → (doubled:ℝ) = 2*value F) (grid : GridOpt G c k) :
    ∃ ps : Counts G, Optimal G c (interpret k ps) ∧ (∀ z ∈ ps, 0 < z.2) ∧
      (∀ e, loadUnits ps e ≤ k*c e) ∧ rewardUnits ps = doubled*k/2 := by
  obtain ⟨F,opt,gr⟩ := grid
  let qs := stockCounts k F
  have eq : interpret k qs = F := interpret_stockCounts hk F gr
  let ps := positiveCounts qs
  have best : Optimal G c (interpret k ps) := positiveCounts_optimal (eq.symm ▸ opt)
  have realK : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨ps,best,fun z hz => (List.mem_filter.mp hz).2 |> of_decide_eq_true,?_,?_⟩
  · intro e
    have b := best.1.2 e
    rw [load_interpret, div_le_iff₀ realK,mul_comm] at b
    exact_mod_cast b
  · have v := attains _ best
    rw [value_interpret,← mul_div_assoc,eq_div_iff realK.ne'] at v
    have nat : doubled*k = 2*rewardUnits ps := by exact_mod_cast v
    omega

/-- Try only simple physical routes with a positive bounded multiplicity.
The result contains its achieved reward and all edge-capacity inequalities. -/
def search (G : Network n m) (c : Fin G.nE → ℕ) (k target : ℕ) :=
  if h : target = 0 then some (empty (fun e => k*c e) h)
  else run target (compact (options G (fun e => k*c e) target)) (fun e => k*c e) target

/-- The stopping bound and the multiplicity cap are derived from the checked
optimum in units of the target grid. Both are independent of its encoding. -/
def solveAtValue (hk : 0 < k) (c : Fin G.nE → ℕ) (doubled : ℕ)
    (attains : ∀ F, Optimal G c F → (doubled:ℝ) = 2*value F) (grid : GridOpt G c k) : {ps : Counts G // Optimal G c (interpret k ps)} := by
  let t := doubled*k/2
  let s := search G c k t
  have found : s.isSome := by
    change (search G c k t).isSome
    unfold search
    split
    · rfl
    obtain ⟨ps,_,pos,fit,reward⟩ := witness hk c doubled attains grid
    let pool := options G (fun e => k*c e) t
    have all (z) (hz : z ∈ ps) : z ∈ pool :=
      mem_options t _ z (pos z hz) ((weight_le hz).trans_eq reward) (fun e => (singleUse hz e).trans (fit e))
    obtain ⟨qs,len,mem,bounds,v⟩ := remap pool ps all
    exact complete _ _ _ _ qs (len ▸ (length_le ps pos).trans_eq reward) mem
      (fun e => (bounds e).le.trans (fit e)) (v.trans reward)
  let p := s.get found
  refine ⟨p.rows,?_⟩
  have cap := (checkCapacity_sound c k p.rows (decide_eq_true ⟨hk,p.fits⟩)).1
  refine ⟨cap,fun H hH => ?_⟩
  obtain ⟨ps,best,_,_,reward⟩ := witness hk c doubled attains grid
  apply (best.2 H hH).trans_eq
  rw [value_interpret,value_interpret,p.reward,reward]

/-- Use the doubled-objective certificate already available at this node. -/
def solve (hk : 0 < k) (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c = true)
    (grid : GridOpt G c k) : {ps : Counts G // Optimal G c (interpret k ps)} :=
  solveAtValue hk c a.doubled (a.value_eq c ok) grid

private theorem used_edge (p : Route G) : ∃ e, p.uses e := by
  have path := p.walksTo
  cases h : p.steps with
  | nil => rw [h] at path; exact (p.distinct (G.terminal_injective path)).elim
  | cons s ss => exact ⟨s.1,by simp [Route.uses,h]⟩

private theorem gain_le_load (z : Route G × ℕ) : gain z ≤ 2 * ∑ e, use z e := by
  obtain ⟨e,h⟩ := used_edge z.1
  have part := Finset.single_le_sum (s := Finset.univ) (f := use z)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ e)
  have wt : z.2 ≤ ∑ i, use z i := by simpa only [use,h,if_true] using part
  have d : dist z.1.src z.1.dst ≤ 2 := by
    cases z.1.src <;> cases z.1.dst <;> simp [dist] <;> split <;> decide
  exact Nat.mul_le_mul d wt

private theorem total_load (ps : Counts G) : rewardUnits ps ≤ 2 * ∑ e, loadUnits ps e := by
  induction ps with
  | nil => simp [rewardUnits,loadUnits]
  | cons z zs ih =>
    simp only [gain_cons,use_cons,Finset.sum_add_distrib,Nat.mul_add]
    exact Nat.add_le_add (gain_le_load z) ih

private theorem unit_options (c : Fin G.nE → ℕ) (unit : ∀ e, c e ≤ 1) (k target : ℕ) :
    (options G (fun e => k*c e) target).length ≤ k*(SimpleRouteEnumeration.routes G).length := by
  rw [Nat.mul_comm]
  apply SimpleRouteEnumeration.flatMap_length_le
  intro p _
  simp only [List.length_map,List.length_reverse,List.length_range]
  have path := p.walksTo
  cases h : p.steps with
  | nil => rw [h] at path; exact (p.distinct (G.terminal_injective path)).elim
  | cons s ss =>
    exact (min_le_left _ _).trans (by simpa using Nat.mul_le_mul_left k (unit s.1))

/-- On a unit-capacity child, the actual search has at most `2*k*|E|`
levels and at most `k` weights per oriented simple terminal path. -/
theorem unit_limits (hk : 0 < k) (c : Fin G.nE → ℕ) (unit : ∀ e, c e ≤ 1)
    (a : Answer G) (ok : a.check c = true) (grid : GridOpt G c k) :
    let t := a.doubled*k/2
    t ≤ 2*k*G.nE ∧
      (compact (options G (fun e => k*c e) t)).length ≤ k*((n+m)*(G.nE+1)^G.nV) := by
  obtain ⟨ps,_,_,fits,h⟩ := witness hk c a.doubled (a.value_eq c ok) grid
  constructor
  · have per (e : Fin G.nE) : loadUnits ps e ≤ k :=
      (fits e).trans (by simpa using Nat.mul_le_mul_left k (unit e))
    have total := Finset.sum_le_sum (s := Finset.univ) (fun e _ => per e)
    have bound := (total_load ps).trans (Nat.mul_le_mul_left 2 total)
    simpa [h,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bound
  · exact (compact_length _).trans ((unit_options c unit k _).trans
      (Nat.mul_le_mul_left k (SimpleRouteEnumeration.routes_length G)))

end Multiflow.DoubleClique.BoundedGridSearch
