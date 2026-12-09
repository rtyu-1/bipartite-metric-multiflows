import Multiflow.Complexity.Recursion.DoubleCliqueShortcutCapacity
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedReduction
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCachedTerminalCuts
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLastExit

/-! Expand a compressed unit route back onto the actual capacitated edges,
in either direction, preserving its grid and charging its traversals to
the certified original edge budgets. -/
namespace Multiflow.DoubleClique.GeneratorChannels

open GeneratorAssembly Island
open private append_walk from Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring
open private total total_mono value_packetStock load_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock

variable {n m : ℕ} (G : Network n m)
private abbrev Steps := List (Fin G.nE × Fin G.nV)

/-- Write each traversed edge with its old departure as its new destination;
one final list reversal produces the backwards walk. -/
private def preceding (u : Fin G.nV) : Steps G → Steps G
  | [] => []
  | (e,v)::xs => (e,u)::preceding v xs

private theorem preceding_walk (u v : Fin G.nV) (xs : Steps G) (hw : G.WalksTo u xs v) :
    G.WalksTo v (preceding G u xs).reverse u := by
  induction xs generalizing u with
  | nil => change u=v at hw; exact hw.symm
  | cons a xs ih =>
    obtain ⟨e,w⟩ := a
    rw [preceding,List.reverse_cons]
    exact append_walk (ih w hw.2) ⟨hw.1.symm,rfl⟩

private def cost (e : Fin G.nE) (xs : Steps G) : ℕ :=
  (xs.map fun a => if a.1=e then 1 else 0).sum

private theorem preceding_cost (e : Fin G.nE) (u : Fin G.nV) (xs : Steps G) :
    cost G e (preceding G u xs).reverse = cost G e xs := by
  have eq (ys : Steps G) (v : Fin G.nV) : cost G e (preceding G v ys) = cost G e ys := by
    induction ys generalizing v with
    | nil => rfl
    | cons a ys ih => exact congrArg ((if a.1=e then 1 else 0) + ·) (ih a.2)
  simpa [cost] using eq xs u

private def oriented (a : Expansion G) (v : Fin G.nV) :=
  if v = a.dst then a.steps else (preceding G a.src a.steps).reverse

private theorem oriented_walk (a : Expansion G) {u v : Fin G.nV}
    (join : (a.src,a.dst) = (u,v) ∨ (a.src,a.dst) = (v,u)) :
    G.WalksTo u (oriented G a v) v := by
  rcases join with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simpa [oriented] using a.walk
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    by_cases eq : a.src=a.dst
    · simpa [oriented,eq] using a.walk
    · simpa [oriented,eq] using preceding_walk G a.src a.dst a.steps a.walk

private theorem oriented_cost (a : Expansion G) (v : Fin G.nV) (e : Fin G.nE) :
    cost G e (oriented G a v) = a.bill G e := by
  unfold oriented
  split
  · rfl
  · exact preceding_cost G e a.src a.steps

variable (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2)

private def expand (xs : Steps (compressed G D ps parity)) : Steps G :=
  xs.flatMap fun z => oriented G (expansion G D ps parity z.1) z.2

private theorem expand_walk {u v} {xs : Steps (compressed G D ps parity)}
    (walk : (compressed G D ps parity).WalksTo u xs v) : G.WalksTo u (expand G D ps parity xs) v := by
  induction xs generalizing u with
  | nil => exact walk
  | cons z xs ih =>
    obtain ⟨e,w⟩ := z
    have join := walk.1
    unfold Network.Joins at join
    rw [expansion_ends] at join
    exact append_walk (oriented_walk G _ join) (ih walk.2)

private theorem expand_cost (xs : Steps (compressed G D ps parity)) (e : Fin G.nE) :
    cost G e (expand G D ps parity xs) = (xs.map fun z => (expansion G D ps parity z.1).bill G e).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change cost G e (oriented G (expansion G D ps parity z.1) z.2 ++ expand G D ps parity xs) = _
    have both (l r : Steps G) : cost G e (l++r) = cost G e l + cost G e r := by simp [cost]
    rw [both,oriented_cost,ih]
    rfl

private theorem cost_count (xs : Steps G) (e : Fin G.nE) : cost G e xs = (xs.map Prod.fst).count e := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.1=e <;> simp [cost,List.count_cons,beq_iff_eq,h,Nat.add_comm] at ih ⊢ <;> exact ih

private theorem used_sum {H : Network n m} (p : Route H) (bill : Fin H.nE → ℕ) :
    (p.steps.map (fun z => bill z.1)).sum = ∑ f, if p.uses f then bill f else 0 := by
  let es := p.steps.map Prod.fst
  have key : Finset.univ.filter (fun f => p.uses f = true) = es.toFinset := by
    ext f; simp [Route.uses,es,List.contains_iff_mem]
  rw [←Finset.sum_filter,key,List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
  simp [es,List.map_map,Function.comp_def]

private abbrev Roots := Vector (Option (Terminal n m)) G.nV

private def readSteps (roots : Roots G) (mapped : roots = OptimizedPricing.SparseNewton.Prepared.owners G)
    (p : Route (compressed G D ps parity)) (xs : Steps G) (same : xs = expand G D ps parity p.steps) :
    {r : List (Route G) × ℕ // (dist p.src p.dst ≤ packetReward r.1 ∧ ∀ e,
      packetHits r.1 e ≤ ∑ f, if p.uses f then (expansion G D ps parity f).bill G e else 0) ∧
      r.2 ≤ G.nV + p.steps.length + 3*xs.length+1} := by
  have walk : G.WalksTo (G.terminal p.src) xs (G.terminal p.dst) := same.symm ▸ expand_walk G D ps parity p.walksTo
  let drop := Sewing.lastExitSteps xs walk
  let run := Sewing.lastExitWithWork xs walk
  let pack := Sewing.cutWithWork roots mapped p.src p.dst run.1 drop.property.1 drop.property.2.1
  refine ⟨(pack.val.1,G.nV+p.steps.length+run.2+pack.val.2),⟨pack.property.2.1,fun e => ?_⟩,?_⟩
  · change ((pack.val.1.flatMap Route.steps).map Prod.fst).count e ≤ _
    rw [pack.property.1,←used_sum p,←expand_cost,←same,cost_count]
    exact (drop.property.2.2.map Prod.fst).count_le e
  · have work := (Sewing.lastExitWithWork_spec xs walk).2
    have short : run.1.length ≤ xs.length := drop.property.2.2.length_le
    have probes : pack.val.2 = run.1.length := pack.property.2.2
    change G.nV+p.steps.length+run.2+pack.val.2 ≤ _
    change run.2 ≤ _ at work
    omega

private def cachedSteps (entries : Array (Expansion G)) (valid : entries = (expansions G D ps parity).toArray)
    (p : Route (compressed G D ps parity)) : {xs : Steps G // xs = expand G D ps parity p.steps} :=
  let lookup (f : Fin (compressed G D ps parity).nE) := entries[f.val]'(by
    rw [valid,List.size_toArray,expansion_size]; exact f.isLt)
  let result := p.steps.flatMap fun a => oriented G (lookup a.1) a.2
  ⟨result,by subst entries; rfl⟩

/-- Concatenate the stored physical expansions of a child route, erase cycles,
and split at true terminals. Every surviving original occurrence is charged
to an edge used by the child route. -/
def readCompressedPacket (p : Route (compressed G D ps parity)) :
    {R : List (Route G) // dist p.src p.dst ≤ packetReward R ∧ ∀ e,
      packetHits R e ≤ ∑ f, if p.uses f then (expansion G D ps parity f).bill G e else 0} :=
  let report := readSteps G D ps parity _ rfl p (expand G D ps parity p.steps) rfl
  ⟨report.val.1,report.property.1⟩

private theorem stock_bill {H : Network n m} (F : Stock H) (b : Fin H.nE → ℕ) :
    total F (fun p => ((∑ f, if p.uses f then b f else 0 : ℕ) : ℝ)) = ∑ f, (b f : ℝ) * load F f := by
  induction F with
  | nil => simp [total,load]
  | cons z F ih =>
    change ((∑ f, if z.1.uses f then b f else 0 : ℕ) : ℝ) * z.2 + total F (fun p => ((∑ f, if p.uses f then b f else 0 : ℕ) : ℝ)) = _
    rw [ih,Nat.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    cases h : z.1.uses f <;> simp [load,h,mul_add]

private def readBatch (entries : Array (Expansion G)) (valid : entries = (expansions G D ps parity).toArray)
    (roots : Roots G) (mapped : roots = OptimizedPricing.SparseNewton.Prepared.owners G) :
    Counts (compressed G D ps parity) → Counts G × ℕ
  | [] => ([],0)
  | (p,z)::rows =>
    let xs := cachedSteps G D ps parity entries valid p
    let report := readSteps G D ps parity roots mapped p xs.val xs.property
    let more := readBatch entries valid roots mapped rows
    ((report.val.1.map fun q => (q,z)) ++ more.1,report.val.2+more.2)

/-- Build one indexed expansion array and one terminal-owner table for the
whole stock. The counter includes compressed-edge lookups, per-route visited
table initialization, last-exit touches and all terminal-cut probes. -/
def readCompressedWithWork (answer : Counts (compressed G D ps parity)) : Counts G × ℕ :=
  let roots := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  let batch := readBatch G D ps parity (expansions G D ps parity).toArray rfl roots.value rfl answer
  (batch.1,roots.ops+batch.2)

def readCompressedCounts (answer : Counts (compressed G D ps parity)) : Counts G :=
  (readCompressedWithWork G D ps parity answer).1

private theorem readCompressedCounts_eq (answer : Counts (compressed G D ps parity)) :
    readCompressedCounts G D ps parity answer =
      BoundedReduction.copyCounts (fun p => (readCompressedPacket G D ps parity p).val) answer := by
  induction answer with
  | nil => rfl
  | cons z rows ih =>
    exact congrArg (((readCompressedPacket G D ps parity z.1).val.map fun q => (q,z.2)) ++ ·) ih

theorem projectCompressed_stock (pos : 0 < D) (F : Stock (compressed G D ps parity))
    (fit : Feasible _ (fun _ => 1) F) :
    let out := packetStock F (fun p => (readCompressedPacket G D ps parity p).val)
    Feasible G (ReserveCore.core D ps parity) out ∧ value F ≤ value out := by
  let pack := fun p => (readCompressedPacket G D ps parity p).val
  change Feasible G _ (packetStock F pack) ∧ value F ≤ value (packetStock F pack)
  refine ⟨⟨?_,fun e => ?_⟩,?_⟩
  · intro a ha
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    exact fit.1 z hz
  · let b (f : Fin (compressed G D ps parity).nE) := (expansion G D ps parity f).bill G e
    apply (load_packetStock F pack fit.1 e).trans
    apply (total_mono F fit.1 _ (fun p => ((∑ f, if p.uses f then b f else 0 : ℕ) : ℝ)) ?_).trans
    · rw [stock_bill]
      have lim (f : Fin (compressed G D ps parity).nE) : (b f : ℝ) * load F f ≤ b f := by
        simpa only [Nat.cast_one,mul_one] using mul_le_mul_of_nonneg_left (fit.2 f) (Nat.cast_nonneg (b f))
      exact (Finset.sum_le_sum (fun f _ => lim f)).trans (by exact_mod_cast expansion_capacity G D ps pos parity e)
    · intro z _ _
      exact Nat.cast_le.mpr ((readCompressedPacket G D ps parity z.1).property.2 e)
  · rw [value_packetStock]
    apply total_mono F fit.1 (fun p => (dist p.src p.dst : ℝ)) _
    intro z _ _
    exact Nat.cast_le.mpr (readCompressedPacket G D ps parity z.1).property.1

theorem readCompressed_feasible (pos : 0 < D) {K : ℕ} (rows : Counts (compressed G D ps parity))
    (fit : Feasible _ (fun _ => 1) (interpret K rows)) :
    let F := interpret K (readCompressedCounts G D ps parity rows)
    Feasible G (ReserveCore.core D ps parity) F ∧ value (interpret K rows) ≤ value F := by
  let pack := fun p => (readCompressedPacket G D ps parity p).val
  have out : interpret K (readCompressedCounts G D ps parity rows) = packetStock (interpret K rows) pack := by
    rw [readCompressedCounts_eq]
    exact BoundedReduction.interpret_copyCounts pack rows
  dsimp only
  rw [out]
  exact projectCompressed_stock G D ps parity pos _ fit

end Multiflow.DoubleClique.GeneratorChannels
