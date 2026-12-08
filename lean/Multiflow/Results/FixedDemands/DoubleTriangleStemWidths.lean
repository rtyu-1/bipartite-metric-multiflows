import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalTable
import Multiflow.Results.FixedDemands.DoubleCliqueTriangle

/-! Precision at the interface between prescribed integer demands and the
compact metric solver. Both capacity maxima and the six quotas refer to
the original instance, before the construction of its private stems. -/
namespace Multiflow.DoubleClique.TriangleWidths

open Island.ActiveTerminals

def maxCapacity (G : Instance) := Finset.univ.sup G.capacity
def maxDemand (G : Instance) := Commodity.all.toFinset.sup G.demand

def input (G : Instance) := 2+G.nV+G.nE+(maxCapacity G).size+(maxDemand G).size

abbrev stemGraph (G : Instance) := Triangle.network (Stems.attach G)
abbrev compact (G : Instance) := prepare (stemGraph G) 3 3

/-- The indexed table used when handing the private-stem capacities to the solver. -/
def capacityTable (G : Instance) : Vector ℕ (G.nE+6) :=
  let stems := Vector.ofFn (Stems.taggedDegree G.demand)
  Vector.ofFn (Fin.addCases G.capacity (fun i : Fin 6 => stems[i]))

theorem capacityTable_eq (G : Instance) :
    (fun e : Fin (G.nE+6) => (capacityTable G)[e]) = (Stems.attach G).capacity := by
  funext e
  simp only [capacityTable,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,Stems.attach,Stems.demandDegree_site]

private theorem all_commodities (k : Commodity) : k ∈ Commodity.all := by
  obtain ⟨s,p⟩ := k
  cases s <;> cases p <;> decide

theorem demand_le (G : Instance) (k : Commodity) : G.demand k ≤ maxDemand G :=
  Finset.le_sup (List.mem_toFinset.mpr (all_commodities k))

theorem cap_le (G : Instance) (e : Fin G.nE) : G.capacity e ≤ maxCapacity G :=
  Finset.le_sup (Finset.mem_univ e)

private theorem sixfold (M z : ℕ) (h : z≤6*M) : z.size≤M.size+3 := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have := Nat.lt_size_self M
  norm_num
  omega

/-- Every partial sum of the six demands, including the masked sums in
`Stems.taggedDegree`, fits in three more bits than the largest demand. -/
theorem demand_subtotal (G : Instance) (xs : List Commodity) (sub : xs.Sublist Commodity.all)
    (keep : Commodity → Bool) :
    ((xs.map (fun k => if keep k then G.demand k else 0)).sum).size ≤ (maxDemand G).size+3 := by
  apply sixfold
  have len : xs.length≤6 := sub.length_le
  calc
    _ ≤ (xs.map (fun _ => maxDemand G)).sum := List.sum_le_sum fun i _ => by
      split <;> first | exact demand_le G i | exact Nat.zero_le _
    _ = xs.length*maxDemand G := by simp [List.map_const',List.sum_replicate]
    _ ≤ _ := Nat.mul_le_mul_right _ len

theorem tagged_bits (G : Instance) (a : Fin 6) :
    (Stems.taggedDegree G.demand a).size≤(maxDemand G).size+3 :=
  demand_subtotal G _ (List.Sublist.refl _) (fun k => Stems.inc k a)

theorem stem_cap_bits (G : Instance) (e : Fin (G.nE+6)) :
    ((Stems.attach G).capacity e).size≤max (maxCapacity G).size ((maxDemand G).size+3) := by
  refine Fin.addCases (fun i => ?_) (fun a => ?_) e
  · rw [show (Stems.attach G).capacity (i.castAdd 6) = G.capacity i from Stems.cap_old G i]
    exact (Nat.size_le_size (cap_le G i)).trans (le_max_left ..)
  · rw [show (Stems.attach G).capacity (a.natAdd G.nE) = G.demandDegree (Stems.site G a) from Stems.cap_fresh G a,
      Stems.demandDegree_site]
    exact (tagged_bits G a).trans (le_max_right ..)

theorem stem_max_bits (G : Instance) :
    (Finset.univ.sup (Stems.attach G).capacity).size≤max (maxCapacity G).size ((maxDemand G).size+3) := by
  let M := max (maxCapacity G).size ((maxDemand G).size+3)
  apply Nat.size_le.mpr
  have fit : Finset.univ.sup (Stems.attach G).capacity ≤ 2^M-1 := by
    apply Finset.sup_le
    intro e _
    have := Nat.size_le.mp (stem_cap_bits G e)
    change (Stems.attach G).capacity e < 2^M at this
    omega
  have pos : 0<2^M := by positivity
  change _<2^M
  omega

/-- An active-terminal view retains original vertex names injectively. -/
theorem view_size (G : Instance) (T : View (stemGraph G)) : T.size≤G.nV+6 := by
  simpa using Fintype.card_le_of_injective _ T.vertex.injective

theorem compact_input (G : Instance) (T : View (stemGraph G)) :
    InputPolynomial.input T.graph (Stems.attach G).capacity ≤ 9*input G := by
  have size := view_size G T
  have bits := stem_max_bits G
  change 2+T.size+(G.nE+6)+_ ≤ 9*(2+G.nV+G.nE+(maxCapacity G).size+(maxDemand G).size)
  omega

private theorem bits_of_le (a bound : ℕ) (h : a≤bound) : a.size≤bound :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans h

/-- Input, copy, scan, and index registers exposed by the actual preparation. -/
structure Registers (G : Instance) (W : ℕ) : Prop where
  originalCapacity : ∀ e, (G.capacity e).size≤W
  originalDemand : ∀ k, (G.demand k).size≤W
  subtotals : ∀ (xs : List Commodity), xs.Sublist Commodity.all → ∀ mask : Commodity → Bool,
    ((xs.map (fun k => if mask k then G.demand k else 0)).sum).size≤W
  stems : ∀ a, (Stems.taggedDegree G.demand a).size≤W
  table : ∀ e : Fin (G.nE+6), (capacityTable G)[e].size≤W
  vertices : ∀ v : Fin (stemGraph G).nV, v.val.size≤W
  edges : ∀ e : Fin (stemGraph G).nE, e.val.size≤W
  retained : (compact G).value.size.size≤W
  names : ∀ v, ((compact G).value.vertex v).val.size≤W
  endpoints : ∀ e, (((compact G).value.endpoints e).1).val.size≤W ∧
    (((compact G).value.endpoints e).2).val.size≤W
  roots : ∀ t, ((compact G).value.terminal t).val.size≤W
  red : ∀ i, ((compact G).value.redTag i).val.size≤W
  blue : ∀ i, ((compact G).value.blueTag i).val.size≤W
  scanCounters : ∀ i≤2*(G.nE+6)+6, i.size≤W
  preparationCost : (compact G).ops.size≤W

theorem Registers.mono {G : Instance} {W U : ℕ} (r : Registers G W) (h : W≤U) : Registers G U :=
  ⟨fun e => (r.originalCapacity e).trans h, fun k => (r.originalDemand k).trans h,
   fun xs sub keep => (r.subtotals xs sub keep).trans h, fun a => (r.stems a).trans h,
   fun e => (r.table e).trans h, fun v => (r.vertices v).trans h, fun e => (r.edges e).trans h,
   r.retained.trans h, fun v => (r.names v).trans h,
   fun e => ⟨(r.endpoints e).1.trans h,(r.endpoints e).2.trans h⟩,
   fun t => (r.roots t).trans h,fun i => (r.red i).trans h, fun i => (r.blue i).trans h,
   fun i hi => (r.scanCounters i hi).trans h, r.preparationCost.trans h⟩

/-- One polynomial controls the actual six-stem capacity table and compact lookup tables. -/
theorem registers (G : Instance) : Registers G (10000*(input G)^2) := by
  let L := input G
  have lower : 2≤L := by unfold L input; omega
  have linear : L≤L^2 := Nat.le_self_pow (by decide : 2≠0) L
  have vertex : G.nV+6≤3*L := by unfold L input; omega
  have edge : 2*(G.nE+6)+6+1≤10*L := by unfold L input; omega
  have scan : 2*(G.nE+6)+6≤10*L := by omega
  have tags : (maxDemand G).size+3 ≤ 3*L := by unfold L input; omega
  have caps : (maxCapacity G).size ≤ L := by unfold L input; omega
  have width : 10*L≤10000*(input G)^2 := by change _≤10000*L^2; omega
  have vFits (v : Fin (G.nV+6)) := bits_of_le v.val _ (show v.val≤10*L from by have := v.isLt; omega)
  have tSize := view_size G (compact G).value
  have tFits (v : Fin (compact G).value.size) := bits_of_le v.val _ (show v.val≤10*L from by have := v.isLt; omega)
  have tagFits (i : Fin 3) := bits_of_le i.val _ (show i.val≤10*L from by have := i.isLt; omega)
  refine ⟨fun e => (Nat.size_le_size (cap_le G e)).trans (by omega),
    fun k => (Nat.size_le_size (demand_le G k)).trans (by omega),
    fun xs sub mask => (demand_subtotal G xs sub mask).trans (by omega),
    fun a => (tagged_bits G a).trans (by omega), ?_, fun v => (vFits v).trans width, ?_,
    (bits_of_le _ _ (show (compact G).value.size≤10*L from by omega)).trans width,
    fun v => (vFits _).trans width, fun e => ⟨(tFits _).trans width,(tFits _).trans width⟩,
    fun t => (tFits _).trans width,fun i => (tagFits _).trans width,fun i => (tagFits _).trans width,
    fun i hi => (bits_of_le _ _ (hi.trans scan)).trans width, ?_⟩
  · intro e
    have h := stem_cap_bits G e
    have eq := congrFun (capacityTable_eq G) e
    change (capacityTable G)[e] = _ at eq
    rw [eq]
    omega
  · intro e
    have h : e.val<G.nE+6 := e.isLt
    exact (bits_of_le e.val _ (show e.val≤10*L from by omega)).trans width
  · apply bits_of_le
    have cost := prepare_ops (stemGraph G) 3 3
    change (compact G).ops≤24*(2*(G.nE+6)+6+1)^2+48*(2*(G.nE+6)+6+1) at cost
    have sq := Nat.pow_le_pow_left edge 2
    calc
      _ ≤ _ := cost
      _ ≤ 24*(10*L)^2+48*(10*L) := Nat.add_le_add (Nat.mul_le_mul_left _ sq) (Nat.mul_le_mul_left _ edge)
      _ ≤ 10000*(input G)^2 := by change _≤10000*L^2; nlinarith only [linear]

end Multiflow.DoubleClique.TriangleWidths
