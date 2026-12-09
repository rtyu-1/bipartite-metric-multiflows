import Multiflow.Results.FixedDemands.DoubleTrianglePeelWork
import Mathlib.Data.Nat.Size

/-! Numerical reads and writes in whole-bottleneck physical-arc decomposition. -/
namespace Multiflow.DoubleTrianglePeelWidths
open AlgorithmFlow AlgorithmFlow.PhysicalPeel ThreeTerminal ThreeTerminal.Paths
open private cacheArcs cacheArcs_eq arcs_length peelTable roundBudget scanBudget single Single Single.value Single.ops Single.bound
  grow first first_spec pool pool_bound Multiflow.AlgorithmFlow.PhysicalPeel.search
  from Multiflow.Results.FixedDemands.DoubleTrianglePeelWork
open private rows from Multiflow.Algorithm.Certificates.AlgorithmFlow
variable {G : Instance}

private def starting (P : ArcPoint G) (j : Commodity) := cacheArcs G (P.numerator j)

/-- The work result read by the actual per-commodity path-record writer. -/
def measured (P : ArcPoint G) (j : Commodity) :=
  let cap := starting P j
  have eq : cap=P.numerator j := funext (cacheArcs_eq G _)
  have card : Fintype.card (Arc G)=2*G.nE := by simp [Arc,Nat.mul_comm]
  (peelTable (tail G) (head G) (arcs G) (all_arcs G) (card.trans (arcs_length G).symm).le
    (cacheArcs G) (cacheArcs_eq G) (G.source j) (G.target j) (ne_ends G j)
    cap (P.denominator*G.demand j) (eq.symm ▸ P.balance j)).val

private def records (P : ArcPoint G) (j : Commodity) :=
  rows G j (starting P j) (measured P j).value.paths (measured P j).value.valid

theorem shorten_records (P : ArcPoint G) :
    (shorten G P).value=(Commodity.all.map (records P)).flatten := by
  change ((Commodity.all.map (fun j => ((Single.value (single G P j)),(Single.ops (single G P j))))).map Prod.fst).flatten=_
  simp only [List.map_map,Function.comp_def]
  rfl

private theorem all_mem (j : Commodity) : j∈Commodity.all := by
  obtain ⟨side,pair⟩ := j
  cases side <;> cases pair <;> decide

theorem numerator_le (P : ArcPoint G) (j : Commodity) (a : Arc G) :
    P.numerator j a ≤ P.denominator*G.capacity a.1 := by
  obtain ⟨e,b⟩ := a
  let f := fun j => P.numerator j (e,false)+P.numerator j (e,true)
  have h : f j≤(Commodity.all.map f).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (all_mem j))
  have total := P.capacity e
  change _≤P.denominator*G.capacity e
  dsimp only [f] at h
  cases b <;> omega

/-- A suffix of the real output together with the residual table and
outstanding demand immediately before processing that suffix. -/
inductive State {E : Type} [DecidableEq E] :
    (E→ℕ) → ℕ → List (List E × ℕ) → (E→ℕ) → ℕ → List (List E × ℕ) → Prop where
  | now {c r ps} : State c r ps c r ps
  | next {c r es z ps d q qs} (s : State (fun e => if e∈es then c e-z else c e)
      (r-z) ps d q qs) : State c r ((es,z)::ps) d q qs

private theorem state_bounds {E : Type} [DecidableEq E] {c d : E→ℕ} {r q : ℕ} {ps qs}
    (walk : State c r ps d q qs) (trace : Bottlenecks c r ps) :
    Bottlenecks d q qs ∧ (∀e,d e≤c e) ∧ q≤r := by
  induction walk with
  | now => exact ⟨trace,fun _ => le_rfl,le_rfl⟩
  | @next c r es z ps d q qs _ ih =>
    cases trace with
    | cons _ _ rest =>
      obtain ⟨good,cap,need⟩ := ih rest
      exact ⟨good,fun e => (cap e).trans (by dsimp only; split <;> omega),need.trans (Nat.sub_le ..)⟩

private theorem bottle_le {E : Type} (c : E→ℕ) (r : ℕ) (xs : List E) : bottle c r xs≤r := by
  induction xs with
  | nil => exact le_rfl
  | cons e es ih => exact (min_le_right ..).trans ih

/-- All cache cells and quota reads at each visited residual state, and the
intermediate minima, both subtraction results and rematerialized cells of
each visited round. The minimum bound covers every recursive suffix call. -/
structure Data (P : ArcPoint G) (j : Commodity) (cap quota : ℕ) : Prop where
  states : ∀ d r qs, State (starting P j) (P.denominator*G.demand j) (measured P j).value.paths d r qs →
    r≤quota ∧ ∀e,d e≤cap
  rounds : ∀ d r es z qs, State (starting P j) (P.denominator*G.demand j) (measured P j).value.paths d r ((es,z)::qs) →
    z=bottle d r es ∧ z≤quota ∧ r-z≤quota ∧
    (∀ suffix : List (Arc G), suffix <:+ es → bottle d r suffix≤quota) ∧
    (∀ a, d a-z≤cap ∧ cacheArcs G (fun e => if e∈es then d e-z else d e) a≤cap)

theorem data (P : ArcPoint G) (j : Commodity) (C D : ℕ)
    (cap : ∀e,G.capacity e≤C) (quota : G.demand j≤D) :
    Data P j (P.denominator*C) (P.denominator*D) := by
  have initial (e) : starting P j e≤P.denominator*C :=
    (cacheArcs_eq G _ e).le.trans ((numerator_le P j e).trans (Nat.mul_le_mul_left _ (cap e.1)))
  have start := (measured P j).value.trace
  have limit := Nat.mul_le_mul_left P.denominator quota
  constructor
  · intro d r qs st
    obtain ⟨_,cells,need⟩ := state_bounds st start
    exact ⟨need.trans limit,fun e => (cells e).trans (initial e)⟩
  · intro d r es z qs st
    obtain ⟨tr,cells,need⟩ := state_bounds st start
    cases tr with
    | cons eq fit rest =>
      refine ⟨eq,fit.1.trans (need.trans limit),(Nat.sub_le ..).trans (need.trans limit),
        fun suffix _ => (bottle_le ..).trans (need.trans limit),?_⟩
      intro a
      have room := (cells a).trans (initial a)
      rw [cacheArcs_eq]
      exact ⟨(Nat.sub_le ..).trans room,by split <;> omega⟩

/-- Bounds the meter values of every search invocation, including every
recursive tree state and every short-circuit prefix of its candidate scan. -/
structure SearchCounters (G : Instance) : Prop where
  tests : ∀ (test : Arc G→Bool) (xs : List (Arc G)), xs <:+ arcs G →
    (first test xs).ops≤2*G.nE
  grow : ∀ (d : Arc G→ℕ) (s t : Fin G.nV) S sink sub tree,
    (grow (tail G) (head G) d s t (arcs G) (all_arcs G) S sink sub tree).val.ops ≤
      (2*G.nE+2)*scanBudget (2*G.nE)
  search : ∀ (d : Arc G→ℕ) (s t : Fin G.nV),
    (Multiflow.AlgorithmFlow.PhysicalPeel.search (tail G) (head G) d s t (arcs G) (all_arcs G)).val.ops ≤
      (2*G.nE+1)*scanBudget (2*G.nE)
  peel : ∀ (d : Arc G→ℕ) (s t : Fin G.nV) (st : s≠t) (r : ℕ) (law : _),
    (peelTable (tail G) (head G) (arcs G) (all_arcs G)
      (by simp [Arc,arcs_length,Nat.mul_comm]) (cacheArcs G) (cacheArcs_eq G) s t st d r law).val.ops ≤
      (2*G.nE)*roundBudget (2*G.nE)+1
  writer : ∀ (P : ArcPoint G) (j : Commodity),
    (Single.ops (single G P j))=(measured P j).ops+8*(2*G.nE+1)+6*(2*G.nE+1)*((measured P j).value.paths.length+1) ∧
    (Single.ops (single G P j))≤512*(G.nE+1)^4
  total : ∀ P : ArcPoint G, (shorten G P).ops=(Commodity.all.map fun j => (Single.ops (single G P j))).sum+24 ∧
    (shorten G P).ops≤3100*(G.nE+1)^4

theorem searchCounters (G : Instance) : SearchCounters G := by
  constructor
  · intro test xs h
    exact ((first_spec test xs).2.trans h.length_le).trans_eq (arcs_length G)
  · intro d s t S sink sub tree
    apply (grow (tail G) (head G) d s t (arcs G) (all_arcs G) S sink sub tree).property.trans
    rw [arcs_length]
    apply Nat.mul_le_mul_right
    have card := pool_bound (tail G) t (arcs G)
    rw [arcs_length] at card
    omega
  · intro d s t
    simpa only [arcs_length] using (Multiflow.AlgorithmFlow.PhysicalPeel.search (tail G) (head G) d s t (arcs G) (all_arcs G)).property
  · intro d s t st r law
    apply (peelTable (tail G) (head G) (arcs G) (all_arcs G) _ (cacheArcs G) (cacheArcs_eq G)
      s t st d r law).property.trans
    rw [arcs_length]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    simpa [Arc,Nat.mul_comm] using Finset.card_le_univ (active d)
  · intro P j
    exact ⟨rfl,(Single.bound (single G P j))⟩
  · intro P
    refine ⟨?_,(shorten G P).bound⟩
    change ((Commodity.all.map (fun j => ((Single.value (single G P j)),(Single.ops (single G P j))))).map Prod.snd).sum+24=_
    simp only [List.map_map,Function.comp_def]

/-- Operands of the scan-price multiplication, including partial scans
that stop at a successful arc, and the reached-vertex cardinality. -/
theorem grow_operands (G : Instance) (t : Fin G.nV) (S : Finset (Fin G.nV))
    (sub : S ⊆ pool (tail G) t (arcs G)) (test : Arc G→Bool) (xs : List (Arc G))
    (suffix : xs <:+ arcs G) :
    S.card≤2*G.nE+1 ∧ ((first test xs).ops+1)*(8*((arcs G).length+1)+16)≤scanBudget (2*G.nE) := by
  have reach := (Finset.card_le_card sub).trans (pool_bound (tail G) t (arcs G))
  have bill := (searchCounters G).tests test xs suffix
  rw [arcs_length] at reach ⊢
  exact ⟨reach,Nat.mul_le_mul_right _ (Nat.add_le_add_right bill 1)⟩

theorem round_operands (G : Instance) (d : Arc G→ℕ) (s t : Fin G.nV)
    (p : Simple (tail G) (head G) d s t) :
    (active d).card≤2*G.nE ∧ p.edges.length≤2*G.nE ∧
    (Multiflow.AlgorithmFlow.PhysicalPeel.search (tail G) (head G) d s t (arcs G) (all_arcs G)).val.ops+
      16*((arcs G).length+1)*(p.edges.length+1)+10 ≤ roundBudget (2*G.nE) := by
  have card : Fintype.card (Arc G)=2*G.nE := by simp [Arc,Nat.mul_comm]
  have size := (List.Nodup.length_le_card (List.Nodup.of_map (head G) (List.nodup_cons.mp p.simple).2)).trans_eq card
  refine ⟨(Finset.card_le_univ _).trans_eq card,size,?_⟩
  apply Nat.add_le_add_right _ 10
  apply Nat.add_le_add ((searchCounters G).search d s t)
  rw [arcs_length]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right size 1)

theorem writer_fold (P : ArcPoint G) (ws : List ℕ)
    (suffix : ws <:+ Commodity.all.map fun j => Single.ops (single G P j)) :
    ws.sum+24≤3100*(G.nE+1)^4 := by
  obtain ⟨pre,eq⟩ := suffix
  have ⟨total,paid⟩ := (searchCounters G).total P
  rw [total,←eq,List.sum_append] at paid
  omega

end Multiflow.DoubleTrianglePeelWidths
