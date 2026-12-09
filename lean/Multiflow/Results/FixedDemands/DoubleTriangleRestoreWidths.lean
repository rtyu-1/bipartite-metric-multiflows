import Multiflow.Results.FixedDemands.DoubleTrianglePeelWidths
import Multiflow.Results.FixedDemands.DoubleTrianglePhysicalRouting
import Multiflow.Results.FixedDemands.DoubleTriangleRestoreWork
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! Integer registers in recovery of fixed six-demand paths. All suffix
bounds apply to actual recursive calls, including a direction scan stopped
at its first hit. The path multiplicities are never expanded. -/
namespace Multiflow.DoubleTriangleRestoreWidths

open DoubleClique DoubleClique.Island DoubleClique.GeneratorAssembly
open AlgorithmFlow AlgorithmArithmetic.Repack
open private physicalSteps physicalSteps_spec physicalRoute from Multiflow.Results.FixedDemands.DoubleTriangleRestoreWork
open private uses_some_edge row_le_loadUnits loadUnits_le from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
open private Multiflow.DoubleTriangleCountWork.scan Multiflow.DoubleTriangleCountWork.query
  Multiflow.DoubleTriangleCountWork.scan_spec Multiflow.DoubleTriangleCountWork.query_spec
  Multiflow.DoubleTriangleCountWork.cell Multiflow.DoubleTriangleCountWork.atSlot from Multiflow.Results.FixedDemands.DoubleTriangleCountWork
open private count_load from Multiflow.Optimization.Pricing.AlgorithmArithmeticRepack
open private Multiflow.DoubleTriangleMetricRead.move Multiflow.DoubleTriangleMetricRead.move_value from Multiflow.Results.FixedDemands.DoubleTriangleMetricRead
open private Multiflow.DoubleTriangleRouteRead.scan from Multiflow.Results.FixedDemands.DoubleTriangleRouteRead

variable {G : Instance} {k : ℕ}

private theorem all_mem (j : Commodity) : j∈Commodity.all := by
  obtain ⟨side,pair⟩ := j
  cases side <;> cases pair <;> decide

private theorem count_suffix (j : Commodity) (a : Arc G) (P Q : NatStock G) (sub : Q <:+ P) :
    count Q j a ≤ count P j a := by
  obtain ⟨xs,rfl⟩ := sub
  induction xs with
  | nil => exact le_rfl
  | cons b bs ih =>
    change _≤_+count (bs++Q) j a
    exact ih.trans (Nat.le_add_left ..)

private theorem count_edge (P : NatStock G) (j : Commodity) (a : Arc G) :
    count P j a≤P.load a.1 := by
  obtain ⟨e,b⟩ := a
  let f := fun j => count P j (e,false)+count P j (e,true)
  have room : f j≤(Commodity.all.map f).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (all_mem j))
  have charge := count_load P e
  dsimp only [f] at room
  cases b <;> dsimp only <;> omega

private theorem weight_le (P : NatStock G) (z : Multiflow.Route G × ℕ) (hz : z∈P) :
    z.2≤P.amount z.1.commodity := by
  induction P with
  | nil => simp at hz
  | cons a as ih =>
    change z.2≤(if decide (a.1.commodity=z.1.commodity) then a.2 else 0)+NatStock.amount as z.1.commodity
    rcases List.mem_cons.mp hz with rfl|h
    · simp
    · exact (ih h).trans (Nat.le_add_left ..)

private theorem strip_scan (xs : List (Fin (G.nE+6) × Fin (G.nV+6))) :
    (Multiflow.DoubleTriangleRouteRead.scan G xs).2 ≤ 2*xs.length := by
  induction xs with
  | nil => simp [Multiflow.DoubleTriangleRouteRead.scan]
  | cons a xs ih =>
    obtain ⟨e,v⟩ := a
    simp only [Multiflow.DoubleTriangleRouteRead.scan,List.length_cons,Nat.mul_succ]
    split <;> (try split) <;> dsimp only <;> omega

/-- Reads of weighted rows, all intermediate per-direction query sums and
both numbers and work-counter in every physical vector cell. -/
structure Counted (P : NatStock G) (Z cap quota : ℕ) : Prop where
  row : ∀ z∈P,z.2≤quota
  steps : ∀ (p : Multiflow.Route G) (xs : List (Fin G.nE × Fin G.nV)), xs <:+ p.steps →
    ∀ a : Arc G, (Multiflow.DoubleTriangleCountWork.scan a xs).2≤4*G.nE
  queries : ∀ j a Q, Q <:+ P →
    (Multiflow.DoubleTriangleCountWork.query j a Q).1≤cap ∧
    (Multiflow.DoubleTriangleCountWork.query j a Q).2≤(4*G.nE+2)*Z
  entries : ∀ j e, let row := Multiflow.DoubleTriangleCountWork.cell P j e
    row.1.1≤cap ∧ row.1.2≤cap ∧ row.2≤2*((4*G.nE+2)*Z)+4
  rowMeters : ∀ i : Fin 6, ∀ sumPart : List ℕ,
    sumPart <:+ List.ofFn (fun e : Fin G.nE =>
      ((DoubleTriangleCountWork.table P).entries[i][e]).2) →
    sumPart.sum+2≤G.nE*(2*((4*G.nE+2)*Z)+4)+2
  tabulation : (DoubleTriangleCountWork.table P).ops≤6*(G.nE*(2*((4*G.nE+2)*Z)+4)+2)

private theorem counted (P : NatStock G) (Z cap quota : ℕ) (length : P.length≤Z)
    (capacity : ∀e,P.load e≤cap) (demand : ∀j,P.amount j≤quota) : Counted P Z cap quota := by
  have queries (j) (a : Arc G) (Q) (sub : Q <:+ P) :
      (Multiflow.DoubleTriangleCountWork.query j a Q).1≤cap ∧
      (Multiflow.DoubleTriangleCountWork.query j a Q).2≤(4*G.nE+2)*Z := by
    have spec := Multiflow.DoubleTriangleCountWork.query_spec j a Q
    exact ⟨spec.1.le.trans ((count_suffix j a P Q sub).trans ((count_edge P j a).trans (capacity a.1))),
      spec.2.trans (Nat.mul_le_mul_left _ (sub.length_le.trans length))⟩
  have cells (j) (e : Fin G.nE) : let row := Multiflow.DoubleTriangleCountWork.cell P j e
      row.1.1≤cap ∧ row.1.2≤cap ∧ row.2≤2*((4*G.nE+2)*Z)+4 := by
    have lo := queries j (e,false) P ⟨[],rfl⟩
    have hi := queries j (e,true) P ⟨[],rfl⟩
    exact ⟨lo.1,hi.1,by change _+_+4≤_; omega⟩
  refine ⟨fun z hz => (weight_le P z hz).trans (demand _),?_,queries,cells,?_,?_⟩
  · intro p xs sub a
    have len := routeArcs_length p
    simp only [routeArcs,List.length_map] at len
    exact (Multiflow.DoubleTriangleCountWork.scan_spec a xs).2.trans (Nat.mul_le_mul_left _ (sub.length_le.trans len))
  · intro i rest sub
    obtain ⟨pre,eq⟩ := sub
    have total : (List.ofFn (fun e : Fin G.nE => ((DoubleTriangleCountWork.table P).entries[i][e]).2)).sum ≤
        G.nE*(2*((4*G.nE+2)*Z)+4) := by
      rw [Fin.sum_ofFn]
      exact (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => by
        simpa [DoubleTriangleCountWork.table] using (cells (Multiflow.DoubleTriangleCountWork.atSlot i) e).2.2)).trans_eq (by simp)
    rw [←eq,List.sum_append] at total
    omega
  · apply (DoubleTriangleCountWork.table_bound P).trans
    gcongr

abbrev Stem (G : Instance) := Triangle.network (Stems.attach G)

private def counters (V E Z : ℕ) := 8192*(V+E+Z+16)^4

def width (V E Z k C D : ℕ) := 8192*(V+E+Z+16)^4+k.size+C.size+D.size

private theorem size_product (x y : ℕ) : (x*y).size≤x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self x).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self y) (by positivity))

/-- Exact register ceilings for the data-independent arithmetic. Each
counter update below is a sum/product of nonnegative integers; its
partial sums are therefore bounded by the same ceiling. -/
structure Meters (V E Z B : ℕ) : Prop where
  ids : V+6≤B ∧ E+6≤B ∧ 6≤B ∧ Z≤B
  restore : (3*(E+6)+8)*Z≤B
  read : (16*E+58)*Z≤B
  orient : 12+6*(E+6)+5*(2*E+2)≤B
  scan : 4*E+2≤B
  cell : 2*((4*E+2)*Z)+4≤B
  table : 6*(E*(2*((4*E+2)*Z)+4)+2)≤B
  prepare : (3*(E+6)+8)*Z+((16*E+58)*Z+6*(E*(2*((4*E+2)*Z)+4)+2))≤B
  step : (2*E+2)*((2*E+1)*(8*(2*E+1)+16)) + 16*(2*E+1)*(2*E+1)+10≤B
  peel : (2*E)*((2*E+1)*((2*E+1)*(8*(2*E+1)+16))+16*(2*E+1)*(2*E+1)+10)+1≤B
  short : 3100*(E+1)^4≤B

private theorem diagonal (x : ℕ) : Meters x x x (8192*(x+16)^4) := by
  constructor
  case ids => exact ⟨by ring_nf; omega,by ring_nf; omega,by ring_nf; omega,by ring_nf; omega⟩
  all_goals ring_nf; omega

private theorem meter_bounds (V E Z : ℕ) : Meters V E Z (counters V E Z) := by
  let x := V+E+Z
  have v : V≤x := by dsimp [x]; omega
  have e : E≤x := by dsimp [x]; omega
  have z : Z≤x := by dsimp [x]; omega
  have d := diagonal x
  refine ⟨⟨(Nat.add_le_add_right v 6).trans d.ids.1,(Nat.add_le_add_right e 6).trans d.ids.2.1,
    d.ids.2.2.1,z.trans d.ids.2.2.2⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact le_trans (by gcongr) d.restore
  · exact le_trans (by gcongr) d.read
  · exact le_trans (by gcongr) d.orient
  · exact le_trans (by gcongr) d.scan
  · exact le_trans (by gcongr) d.cell
  · exact le_trans (by gcongr) d.table
  · exact le_trans (by gcongr) d.prepare
  · exact le_trans (by gcongr) d.step
  · exact le_trans (by gcongr) d.peel
  · exact le_trans (by gcongr) d.short

structure Restored (T : ActiveTerminals.View (Stem G)) (xs : Counts T.graph) (Z cap : ℕ) : Prop where
  rows : ∀ z∈xs,z.2≤cap
  vertices : T.size≤G.nV+6 ∧ T.red≤3 ∧ T.blue≤3
  step : ∀ (p : DoubleClique.Route T.graph) (qs : List (Fin (G.nE+6) × Fin T.size)),
    qs <:+ p.steps → (physicalSteps T qs).ops≤3*(G.nE+6)
  route : ∀ p : DoubleClique.Route T.graph, (physicalRoute T p).ops≤3*(G.nE+6)+8
  suffix : ∀ qs, qs <:+ xs → (T.restoreWithWork qs).ops≤(3*(G.nE+6)+8)*Z
  read : ∀ qs, qs <:+ (T.restoreWithWork xs).value →
    (DoubleTrianglePhysicalRouting.readOriginal qs).ops≤(16*G.nE+58)*Z
  reverse : ∀ p : DoubleClique.Route (Stem G), (DoubleTriangleMetricRead.inspect p).reverseSteps≤G.nE+6
  move : ∀ (u : Fin (G.nV+6)) (qs acc : List (Fin (G.nE+6) × Fin (G.nV+6))) (work : ℕ),
    work+qs.length≤G.nE+6 → (Multiflow.DoubleTriangleMetricRead.move (G:=Stems.attach G) u qs acc work).2≤G.nE+6
  strip : ∀ p : Multiflow.Route (Stems.attach G), ∀ qs, qs <:+ p.steps →
    (Multiflow.DoubleTriangleRouteRead.scan G qs).2≤2*(G.nE+6)
  stripResult : ∀ p : Multiflow.Route (Stems.attach G), (DoubleTriangleRouteRead.route p).2≤2*G.nE+2

private theorem restored (T : ActiveTerminals.View (Stem G)) (xs : Counts T.graph) (hk : 0<k)
    (C Z : ℕ) (core : ∀e,(Stems.attach G).capacity e≤C) (length : xs.length≤Z)
    (opt : Optimal _ (Stems.attach G).capacity (interpret k (T.restoreWithWork xs).value)) :
    Restored T xs Z (k*C) := by
  have eq := (T.restoreWithWork_spec xs).1
  have len : (T.restoreWithWork xs).value.length=xs.length := by rw [eq]; simp [ActiveTerminals.View.counts]
  have stepLen (p : DoubleClique.Route T.graph) : p.steps.length≤G.nE+6 := by
    simpa only [List.length_map,Fintype.card_fin] using (edges_nodup _ p.walksTo p.simple).length_le_card
  constructor
  · intro z hz
    obtain ⟨e,uses⟩ := uses_some_edge (T.route z.1)
    have mem : (T.route z.1,z.2)∈(T.restoreWithWork xs).value := by
      rw [eq]; exact List.mem_map_of_mem hz
    exact (row_le_loadUnits mem uses).trans ((loadUnits_le hk opt.1 e).trans (Nat.mul_le_mul_left _ (core e)))
  · exact ⟨by simpa using Fintype.card_le_of_injective _ T.vertex.injective,
      by simpa using Fintype.card_le_of_injective _ T.redTag.injective,
      by simpa using Fintype.card_le_of_injective _ T.blueTag.injective⟩
  · intro p qs sub
    exact (physicalSteps_spec T qs).2.le.trans (Nat.mul_le_mul_left _ (sub.length_le.trans (stepLen p)))
  · intro p
    change (physicalSteps T p.steps).ops+8≤_
    rw [(physicalSteps_spec T p.steps).2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (stepLen p)) 8
  · intro qs sub
    exact (T.restoreWithWork_spec qs).2.trans (Nat.mul_le_mul_left _ (sub.length_le.trans length))
  · intro qs sub
    exact (DoubleTrianglePhysicalRouting.readOriginal_spec qs).2.2.trans (Nat.mul_le_mul_left _ (sub.length_le.trans (len.le.trans length)))
  · exact DoubleTriangleMetricRead.reverse_bound
  · intro u qs acc work h
    rw [Multiflow.DoubleTriangleMetricRead.move_value]; exact h
  · intro p qs sub
    have step := routeArcs_length p
    simp only [routeArcs,List.length_map] at step
    exact (strip_scan qs).trans (Nat.mul_le_mul_left _ (sub.length_le.trans step))
  · intro p
    have step := routeArcs_length (Stems.project p)
    simp only [routeArcs,List.length_map] at step
    exact (DoubleTriangleRouteRead.route_spec p).2.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ step) 2)

/-- The intermediate physical stock is precisely the one passed to the
directed-count builder. The same built arc point is passed to the peeler. -/
structure Accepted (T : ActiveTerminals.View (Stem G)) (xs : Counts T.graph) (hk : 0<k)
    (C D Z : ℕ) (opt : Optimal _ (Stems.attach G).capacity (interpret k (T.restoreWithWork xs).value))
    (hit : Triangle.fixedCheck G k (T.restoreWithWork xs).value=true) (W : ℕ) : Prop where
  bounds : ∀ a : ℕ, a≤counters G.nV G.nE Z ∨ a≤k*C ∨ a≤k*D → a.size≤W
  meters : Meters G.nV G.nE Z (counters G.nV G.nE Z)
  restore : Restored T xs Z (k*C)
  count : Counted (DoubleTrianglePhysicalRouting.readOriginal (T.restoreWithWork xs).value).value Z (k*C) (k*D)
  prepare : let rows := T.restoreWithWork xs
    rows.ops+(DoubleTrianglePhysicalRouting.prepareOriginal hk rows.value opt hit).ops≤
      (3*(G.nE+6)+8)*Z+((16*G.nE+58)*Z+6*(G.nE*(2*((4*G.nE+2)*Z)+4)+2))
  arcs : let rows := T.restoreWithWork xs
    let P := (DoubleTrianglePhysicalRouting.prepareOriginal hk rows.value opt hit).value.val
    (∀ j a, P.numerator j a = (DoubleTriangleCountWork.table
      (DoubleTrianglePhysicalRouting.readOriginal rows.value).value).get j a) ∧
    (∀ j, DoubleTrianglePeelWidths.Data P j (k*C) (k*D))
  search : DoubleTrianglePeelWidths.SearchCounters G
  output : let P := (DoubleTrianglePhysicalRouting.prepareOriginal hk (T.restoreWithWork xs).value opt hit).value.val
    ∀ z∈(PhysicalPeel.shorten G P).value, z.2≤k*D

theorem accepted (T : ActiveTerminals.View (Stem G)) (xs : Counts T.graph) (hk : 0<k) (C D Z : ℕ)
    (core : ∀e,(Stems.attach G).capacity e≤C) (orig : ∀e,G.capacity e≤C)
    (dem : ∀j,G.demand j≤D) (length : xs.length≤Z)
    (opt : Optimal _ (Stems.attach G).capacity (interpret k (T.restoreWithWork xs).value))
    (hit : Triangle.fixedCheck G k (T.restoreWithWork xs).value=true) {W : ℕ}
    (budget : width G.nV G.nE Z k C D≤W) : Accepted T xs hk C D Z opt hit W := by
  let rows := T.restoreWithWork xs
  have len : rows.value.length≤Z := by
    change (T.restoreWithWork xs).value.length≤Z
    rw [(T.restoreWithWork_spec xs).1]
    simpa only [ActiveTerminals.View.counts,List.length_map] using length
  let prep := DoubleTrianglePhysicalRouting.prepareOriginal hk rows.value opt hit
  have den : prep.value.val.denominator=k := prep.value.property
  refine ⟨?_,meter_bounds ..,restored T xs hk C Z core length opt,?_,?_,?_,
    DoubleTrianglePeelWidths.searchCounters G,?_⟩
  · intro a h
    apply Nat.le_trans _ budget
    rcases h with h|h|h
    · have small : a.size≤a := Nat.size_le.mpr Nat.lt_two_pow_self
      dsimp only [counters,width] at *; omega
    · have small := (Nat.size_le_size h).trans (size_product k C)
      unfold width; omega
    · have small := (Nat.size_le_size h).trans (size_product k D)
      unfold width; omega
  · let stock := DoubleTrianglePhysicalRouting.readOriginal rows.value
    have read := DoubleTrianglePhysicalRouting.readOriginal_spec rows.value
    have good := DoubleTrianglePhysicalRouting.originalRows_spec hk rows.value opt hit
    apply counted _ Z (k*C) (k*D) (read.2.1.trans len)
    · intro e
      rw [read.1]
      exact (good.2 e).trans (Nat.mul_le_mul_left _ (orig e))
    · intro j
      rw [read.1,good.1]
      exact Nat.mul_le_mul_left _ (dem j)
  · exact Nat.add_le_add ((T.restoreWithWork_spec xs).2.trans (Nat.mul_le_mul_left _ length))
      ((DoubleTrianglePhysicalRouting.prepareOriginal_bound hk rows.value opt hit).trans (by gcongr))
  · refine ⟨fun _ _ => rfl,?_⟩
    intro j
    have result := DoubleTrianglePeelWidths.data prep.value.val j C D orig (dem j)
    rwa [den] at result
  · dsimp only
    intro z hz
    have h := (weight_le (PhysicalPeel.shorten G prep.value.val).value z hz).trans_eq
      ((PhysicalPeel.shorten G prep.value.val).amount _)
    rw [den] at h
    exact h.trans (Nat.mul_le_mul_left _ (dem _))

/-- Partial additions in the outer commodity fold on the cells materialized
by the executed table builder. -/
theorem count_fold {P : NatStock G} {Z cap quota : ℕ} (paid : Counted P Z cap quota)
    (ys : List ℕ) (tail : ys <:+ List.ofFn (fun i : Fin 6 =>
      (List.ofFn (fun e : Fin G.nE => ((DoubleTriangleCountWork.table P).entries[i][e]).2)).sum+2)) :
    ys.sum≤6*(G.nE*(2*((4*G.nE+2)*Z)+4)+2) := by
  obtain ⟨pre,eq⟩ := tail
  have total := paid.tabulation
  change (List.ofFn (fun i : Fin 6 =>
    (List.ofFn (fun e : Fin G.nE => ((DoubleTriangleCountWork.table P).entries[i][e]).2)).sum+2)).sum≤_ at total
  rw [←eq,List.sum_append] at total
  omega

/-- All partial original-edge and per-commodity loads of the actual short
output are dominated by its physical capacities and quotas. -/
theorem short_loads (P : ArcPoint G) (Q : NatStock G) (tail : Q <:+ (PhysicalPeel.shorten G P).value) :
    (∀ e,Q.load e≤P.denominator*G.capacity e) ∧ (∀ j,Q.amount j≤P.denominator*G.demand j) := by
  obtain ⟨pre,eq⟩ := tail
  constructor
  · intro e
    have bound := (PhysicalPeel.shorten G P).load e
    rw [←eq,NatStock.load_append] at bound
    omega
  · intro j
    have bound := (PhysicalPeel.shorten G P).amount j
    rw [←eq,NatStock.amount_append] at bound
    omega

end Multiflow.DoubleTriangleRestoreWidths
