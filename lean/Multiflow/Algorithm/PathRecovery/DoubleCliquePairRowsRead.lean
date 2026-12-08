import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedReadVolume
import Multiflow.Complexity.Recursion.DoubleCliquePersistentForkLoop

/-! Reconstruct grid counts on the stable physical IDs of a successful
four-way split. Each appended chord records its two parent arms. The
multiplicity of a child row is carried through all cuts without expansion. -/
namespace Multiflow.DoubleClique.Island.PairRowsRead
open GeneratorAssembly GeneratorChannels ForkValueScan EdgePriceQuery
open private preceding oriented oriented_walk oriented_cost cost cost_count stock_bill used_sum from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
open private append_walk from Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring
open private total total_mono value_packetStock load_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
open private ticks degree_ticks from Multiflow.Existence.Splitting.DoubleCliqueForkRows

variable {n m k r : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
variable (P : ForkRows r G c v)

def graph : Network n m where
  nV := G.nV
  nE := G.nE+r
  terminal := G.terminal
  terminal_injective := G.terminal_injective
  edge := Fin.addCases G.edge (fun i => (P.neighbor (i,false),P.neighbor (i,true)))

def cap : Fin (graph P).nE → ℕ :=
  Fin.addCases (fun e => if ForkRows.kept (v:=v) e then c e else 0) (fun _ => 1)


private def leg (f : Fin (graph P).nE) : Expansion G :=
  Fin.addCases (fun e => ⟨(G.edge e).1,(G.edge e).2,[(e,(G.edge e).2)],⟨.inl rfl,rfl⟩⟩)
    (fun i => ⟨P.neighbor (i,false),P.neighbor (i,true),
      [(P.arm (i,false),v),(P.arm (i,true),P.neighbor (i,true))],
      ⟨(P.joined _).symm,P.joined _,rfl⟩⟩) f

private theorem ends (f : Fin (graph P).nE) :
    (graph P).edge f = ((leg P f).src,(leg P f).dst) := by
  refine Fin.addCases (fun e => ?_) (fun i => ?_) f <;> simp [leg,graph]

private abbrev Steps (H : Network n m) := List (Fin H.nE × Fin H.nV)

private def expand (xs : Steps (graph P)) : Steps G :=
  xs.flatMap fun z => oriented G (leg P z.1) z.2

private theorem expand_walk {u t} {xs : Steps (graph P)}
    (walk : (graph P).WalksTo u xs t) : G.WalksTo u (expand P xs) t := by
  induction xs generalizing u with
  | nil => exact walk
  | cons z xs ih =>
    have join := walk.1
    unfold Network.Joins at join
    rw [ends] at join
    exact append_walk (oriented_walk G _ join) (ih walk.2)

private def legCost (e : Fin G.nE) (xs : Steps G) : ℕ :=
  (xs.map fun a => if a.1=e then 1 else 0).sum

private theorem expand_cost (xs : Steps (graph P)) (e : Fin G.nE) :
    legCost e (expand P xs) = (xs.map fun z => (leg P z.1).bill G e).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change legCost e (oriented G (leg P z.1) z.2 ++ expand P xs) = _
    have both (l r : Steps G) : legCost e (l++r)=legCost e l+legCost e r := by simp [legCost]
    have legPrice : legCost e (oriented G (leg P z.1) z.2)=(leg P z.1).bill G e :=
      oriented_cost G _ _ _
    rw [both,legPrice,ih]
    rfl

theorem leg_capacity (e : Fin G.nE) :
    (∑ f : Fin (graph P).nE, (cap P f)*(leg P f).bill G e)≤c e := by
  change (∑ f : Fin (G.nE+r), (cap P f)*(leg P f).bill G e)≤c e
  rw [Fin.sum_univ_add]
  simp only [leg,cap,Fin.addCases_left,Fin.addCases_right,Expansion.bill,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,one_mul]
  have old (f : Fin G.nE) : (if ForkRows.kept (v:=v) f then c f else 0)*(if f=e then 1 else 0) =
      if f=e then (if ForkRows.kept (v:=v) e then c e else 0) else 0 := by
    by_cases h : f=e <;> simp [h]
  simp_rw [old]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true]
  by_cases arm : ∃ i, P.arm i=e
  · obtain ⟨⟨i,b⟩,rfl⟩ := arm
    have off : ¬ForkRows.kept (v:=v) (P.arm (i,b)) := by
      rcases P.joined (i,b) with h|h <;> simp [ForkRows.kept,h]
    simp only [off,if_false,zero_add,P.live,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
    cases b <;> simp [Finset.sum_ite_eq']
  · have no (i) : P.arm i≠e := fun eq => arm ⟨i,eq⟩
    simp [no]
    split <;> omega

private abbrev Roots (G : Network n m) := Vector (Option (Terminal n m)) G.nV

private theorem expand_length (xs : Steps (graph P)) :
    (expand P xs).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp [expand]
  | cons z xs ih =>
    have bound (j : Fin (graph P).nE) (w : Fin G.nV) :
        (oriented G (leg P j) w).length ≤ 2 := by
      refine Fin.addCases (fun e => ?_) (fun i => ?_) j <;>
        simp only [leg,Fin.addCases_left,Fin.addCases_right,oriented] <;>
        split <;> simp [preceding]
    change ((oriented G (leg P z.1) z.2)++expand P xs).length ≤ 2*(xs.length+1)
    rw [List.length_append]
    have := bound z.1 z.2
    omega

private def packetWork (roots : Roots G) (actual : roots=OptimizedPricing.SparseNewton.Prepared.owners G)
    (p : Route (graph P)) :
    {r : List (Route G) × ℕ // (dist p.src p.dst ≤ packetReward r.1 ∧ ∀ e,
      packetHits r.1 e ≤ ∑ f, if p.uses f then (leg P f).bill G e else 0) ∧
      r.2 ≤ (G.nV+1) + 14*p.steps.length} := by
  let xs := expand P p.steps
  have walk : G.WalksTo (G.terminal p.src) xs (G.terminal p.dst) := expand_walk P p.walksTo
  let drop := Sewing.lastExitSteps xs walk
  let run := Sewing.lastExitWithWork xs walk
  let pack := Sewing.cutWithWork roots actual p.src p.dst run.1 drop.property.1 drop.property.2.1
  refine ⟨(pack.val.1,G.nV+8*p.steps.length+run.2+pack.val.2),⟨pack.property.2.1,fun e => ?_⟩,?_⟩
  · change ((pack.val.1.flatMap Route.steps).map Prod.fst).count e ≤ _
    have count : legCost e (expand P p.steps)=((expand P p.steps).map Prod.fst).count e :=
      cost_count G _ e
    rw [pack.property.1,←used_sum p,←expand_cost,count]
    exact (drop.property.2.2.map Prod.fst).count_le e
  · have work := (Sewing.lastExitWithWork_spec xs walk).2
    change run.2 ≤ 2*xs.length+1 at work
    have short : run.1.length ≤ xs.length := drop.property.2.2.length_le
    have size : xs.length≤2*p.steps.length := expand_length P p.steps
    have probes : pack.val.2 = run.1.length := pack.property.2.2
    omega

private def packet (p : Route (graph P)) :=
  (packetWork P _ rfl p).val.1

private def batch (roots : Roots G) (actual : roots=OptimizedPricing.SparseNewton.Prepared.owners G) :
    Counts (graph P) → Counts G × ℕ
  | [] => ([],0)
  | (p,z)::rest =>
    let one := packetWork P roots actual p
    let tail := batch roots actual rest
    ((one.val.1.map fun r => (r,z))++tail.1,one.val.2+tail.2)

def readWithWork (rows : Counts (graph P)) : Counts G × ℕ :=
  let owners := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  let xs := batch P owners.value rfl rows
  (xs.1,owners.ops+xs.2)

def read (rows : Counts (graph P)) : Counts G := (readWithWork P rows).1

private theorem read_eq (rows : Counts (graph P)) :
    read P rows=BoundedReduction.copyCounts (packet P) rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih => exact congrArg ((((packet P a.1).map fun r => (r,a.2)))++·) ih

theorem read_positive (rows : Counts (graph P)) (h : ∀ a∈rows,0<a.2) :
    ∀ z∈read P rows,0<z.2 := by
  rw [read_eq]
  intro z mem
  obtain ⟨a,ha,part⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp part
  exact h a ha

open private stepSum step_volume from Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedReadVolume

/-- Charge indexed arm lookup and orientation, initialization of the visited
table, every read/write in chronological loop erasure, and terminal-owner
lookups. A positive feasible row need only be stored once at any weight. -/
theorem read_work (hk : 0<k) (rows : Counts (graph P)) (positive : ∀ a∈rows,0<a.2)
    (unit : ∀ e,c e≤1) (fit : Feasible _ (cap P) (interpret k rows)) :
    (readWithWork P rows).2 ≤ G.nV*(n+m)+(G.nV+15)*(k*(G.nE+r)) := by
  let roots := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  have each (ps : Counts (graph P)) : (batch P roots.value rfl ps).2 ≤
      (G.nV+1)*ps.length + 14*stepSum ps := by
    induction ps with
    | nil => simp [batch,stepSum]
    | cons z rest ih =>
      have b := (packetWork P roots.value rfl z.1).property.2
      change _ + (batch P roots.value rfl rest).2 ≤ (G.nV+1)*(rest.length+1)+
        14*(z.1.steps.length+stepSum rest)
      rw [Nat.mul_add,Nat.mul_add]
      omega
  have uf (f : Fin (graph P).nE) : cap P f≤1 := by
    refine Fin.addCases (fun e => ?_) (fun i => ?_) f
    · simp only [cap,Fin.addCases_left]
      split <;> first | exact unit _ | decide
    · simp [cap]
  have ones : Feasible (graph P) (fun _ => 1) (interpret k rows) :=
    ⟨fit.1,fun f => (fit.2 f).trans (Nat.cast_le.mpr (uf f))⟩
  obtain ⟨rs,vol⟩ := step_volume hk rows positive ones
  change stepSum rows ≤ k*(G.nE+r) at vol
  have both := Nat.add_le_add (Nat.mul_le_mul_left (G.nV+1) (rs.trans vol)) (Nat.mul_le_mul_left 14 vol)
  have step : (batch P roots.value rfl rows).2 ≤ (G.nV+15)*(k*(G.nE+r)) :=
    (each rows).trans (both.trans_eq (by ring))
  exact Nat.add_le_add (OptimizedPricing.SparseNewton.Prepared.owner_table_ops G) step

theorem read_feasible (rows : Counts (graph P)) (fit : Feasible _ (cap P) (interpret k rows)) :
    Feasible G c (interpret k (read P rows)) ∧ value (interpret k rows)≤value (interpret k (read P rows)) := by
  let F := interpret k rows
  let pack := packet P
  rw [read_eq,BoundedReduction.interpret_copyCounts]
  change Feasible G c (packetStock F pack) ∧ value F ≤ value (packetStock F pack)
  refine ⟨⟨?_,fun e => ?_⟩,?_⟩
  · intro a ha
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    exact fit.1 z hz
  · let b (f : Fin (graph P).nE) := (leg P f).bill G e
    apply (load_packetStock F pack fit.1 e).trans
    apply (total_mono F fit.1 _ (fun p => ((∑ f, if p.uses f then b f else 0 : ℕ) : ℝ)) ?_).trans
    · rw [stock_bill]
      have lim (f : Fin (graph P).nE) :
          (b f : ℝ) * load F f ≤ (cap P f:ℝ)*b f := by
        rw [mul_comm (cap P f:ℝ)]
        exact mul_le_mul_of_nonneg_left (fit.2 f) (Nat.cast_nonneg _)
      exact (Finset.sum_le_sum (fun f _ => lim f)).trans (by exact_mod_cast leg_capacity P e)
    · intro z _ _
      exact Nat.cast_le.mpr ((packetWork P _ rfl z.1).property.1.2 e)
  · rw [value_packetStock]
    apply total_mono F fit.1 (fun p => (dist p.src p.dst : ℝ)) _
    intro z _ _
    exact Nat.cast_le.mpr (packetWork P _ rfl z.1).property.1.1

/-- A successful scalar test and a particular child optimum yield the actual
grid counts on the parent, with their original physical edge identifiers. -/
def recover (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (exactW : ∀ H, ExactValue H (W H))
    (dual : ∀ H : Network n m, PinnedDuality H) (same : W (graph P) (cap P)=W G c)
    (rows : Counts (graph P)) (opt : Optimal _ (cap P) (interpret k rows)) :
    {out : Counts G // Optimal G c (interpret k out)} := by
  refine ⟨read P rows,?_⟩
  obtain ⟨fit,gain⟩ := read_feasible P rows opt.1
  refine ⟨fit,fun H hH => ?_⟩
  obtain ⟨f,_,parent⟩ := exactW G c
  have child := optimal_value W exactW (dual (graph P)) opt
  have valueEq : value (interpret k rows)=pinnedCost c f := by
    rw [same,parent,bill_cast] at child
    linarith
  exact (weakDuality (pinned_admissible f.val f.property) hH).trans (valueEq.symm.le.trans gain)

theorem degree_at (x : Fin G.nV) : degree (graph P) (cap P) x=if x=v then 0 else degree G c x := by
  rw [degree_ticks]
  change (∑ j : Fin (G.nE+r), cap P j * ticks x ((graph P).edge j))=_
  rw [Fin.sum_univ_add]
  simp only [graph,cap,Fin.addCases_left,Fin.addCases_right,one_mul]
  by_cases atCenter : x=v
  · subst x
    have off (f : Fin G.nE) : (if ForkRows.kept (v:=v) f then c f else 0)*ticks v (G.edge f)=0 := by
      by_cases h : ForkRows.kept (v:=v) f
      · simp [h,ticks,h.1,h.2]
      · simp [h]
    simp_rw [off]
    simp [ticks,P.away]
  · have deg := P.sum_partition (fun e => ticks x (G.edge e))
    have spoke (i) : ticks x (G.edge (P.arm i)) = if P.neighbor i=x then 1 else 0 := by
      rcases P.joined i with h|h <;> simp [ticks,h,Ne.symm atCenter]
    have split : (∑ i, ticks x (G.edge (P.arm i))) =
        ∑ j : Fin r, ticks x (P.neighbor (j,false),P.neighbor (j,true)) := by
      simp_rw [spoke]
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,ticks]
      ac_rfl
    have old (e : Fin G.nE) : (if ForkRows.kept (v:=v) e then c e else 0)*ticks x (G.edge e) =
        if ForkRows.kept (v:=v) e then c e*ticks x (G.edge e) else 0 := by split <;> simp_all
    simp_rw [old]
    rw [←split]
    change _+ (∑ i, ticks x (G.edge (P.arm i)))=_ at deg
    rw [deg,←degree_ticks,if_neg atCenter]

theorem innerEuler (even : InnerEuler G c) : InnerEuler (graph P) (cap P) := by
  intro x ordinary
  rw [degree_at]
  split
  · exact Even.zero
  · exact even x ordinary

end Multiflow.DoubleClique.Island.PairRowsRead
