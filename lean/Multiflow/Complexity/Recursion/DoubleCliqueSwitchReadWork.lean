import Multiflow.Complexity.Recursion.DoubleCliqueSwitchCutWork
import Multiflow.Complexity.Recursion.DoubleCliqueEraseRouteWork
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedReadVolume

/-! Remove padding and undo the switch graph on physical IDs. Each compact
crossing is assigned its original vertex once. Erasure, terminal cuts and
all row copying share the lists subsequently returned to the outer reader. -/
namespace Multiflow.DoubleClique.StockLanes
open SparseTurns SparseTurns.SwitchGraph GeneratorAssembly AlgorithmArithmeticSparse FourValent
open OptimizedPricing.SparseNewton.Prepared
open private readSteps read_walk from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
open private erase erase_eq erase_cost from Multiflow.Complexity.Recursion.DoubleCliqueEraseRouteWork
open private eraseSteps from Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
open private compact_local from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
open private stepSum step_volume from Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedReadVolume
variable {n m k : ℕ}
variable (G : Network n m) (rows : List (Row G))
private abbrev H := network G rows
private abbrev Down := Vector (Fin G.nV) (H G rows).nV
private abbrev Roots := Vector (Option (Terminal n m)) G.nV

private theorem erase_same {G : Network n m} {u v} {xs ys : List (Fin G.nE × Fin G.nV)}
    (same : xs=ys) (wx : G.WalksTo u xs v) (wy : G.WalksTo u ys v) :
    (eraseSteps xs wx).val=(eraseSteps ys wy).val := by cases same;rfl

private theorem cut_same {G : Network n m} (s t : Terminal n m) (xs ys : List (Fin G.nE × Fin G.nV))
    (wx : G.WalksTo (G.terminal s) xs (G.terminal t)) (wy : G.WalksTo (G.terminal s) ys (G.terminal t))
    (dx : (G.terminal s::xs.map Prod.snd).Nodup) (dy : (G.terminal s::ys.map Prod.snd).Nodup)
    (same : xs=ys) : (Sewing.cutRoutes s t xs wx dx).val=(Sewing.cutRoutes s t ys wy dy).val :=
  by cases same;rfl

private def unpad (T : Network n m) (limit : ℕ) (same : limit=T.nE) (p : Route (Pad.graph T)) : Route T := by
  let ys : List (Fin T.nE × Fin T.nV) := p.steps.filterMap fun z =>
    if h : z.1.val<limit then some (⟨z.1.val,h.trans_le same.le⟩,z.2) else none
  let old := PadRead.route T p
  have eq : ys=old.steps := by subst limit;rfl
  exact ⟨p.src,p.dst,p.distinct,ys,eq ▸ old.walksTo,eq ▸ old.simple,eq ▸ old.interior⟩

private theorem unpad_eq (T : Network n m) (limit : ℕ) (same : limit=T.nE) (p : Route (Pad.graph T)) :
    unpad T limit same p=PadRead.route T p := by subst limit;rfl

private def readOne (limit : ℕ) (width : limit=(H G rows).nE) (locality : Local G rows) (down : Down G rows) (correct : down=Vector.ofFn (contract G rows))
    (roots : Roots G) (valid : roots=owners G) (p : Route (Pad.graph (H G rows))) :
    {r : Work (List (Route G)) //
      r.value=(readPacket G rows locality (PadRead.route (H G rows) p)).val ∧
      r.ops≤(G.nV+16)*p.steps.length+1} := by
  let q := unpad (H G rows) limit width p
  have qEq : q=PadRead.route (H G rows) p := unpad_eq _ _ _ _
  let xs : List (Fin G.nE × Fin G.nV) := q.steps.filterMap fun z => if h : z.1.val<G.nE then some (⟨z.1.val,h⟩,down[z.2.val]) else none
  have xe : xs=readSteps G rows q.steps := by
    subst down
    simp [xs,readSteps,Vector.getElem_ofFn,Fin.eta]
  have walk : G.WalksTo (G.terminal q.src) xs (G.terminal q.dst) := by
    simpa only [xe,contract_terminal] using read_walk G rows locality q.walksTo
  let trim := erase (G.terminal q.src) xs
  have eq : trim.value=(eraseSteps xs walk).val := erase_eq xs walk
  have kept : G.WalksTo (G.terminal q.src) trim.value (G.terminal q.dst) ∧
      (G.terminal q.src::trim.value.map Prod.snd).Nodup ∧ trim.value.Sublist xs := eq ▸ (eraseSteps xs walk).property
  let packet := Sewing.cutWithWork roots valid q.src q.dst trim.value kept.1 kept.2.1
  refine ⟨⟨packet.val.1,8*p.steps.length+trim.ops+4*packet.val.2+1⟩,?_,?_⟩
  · rw [←qEq]
    change packet.val.1=_
    rw [show packet.val.1=(Sewing.cutRoutes q.src q.dst trim.value kept.1 kept.2.1).val from
      Sewing.cutWithWork_eq ..]
    dsimp only [readPacket]
    apply cut_same
    exact eq.trans (erase_same xe _ _)
  · have len : q.steps.length=p.steps.length := by rw [qEq];simpa using congrArg List.length (PadRead.route_steps (H G rows) p)
    have xsle : xs.length≤p.steps.length := (List.length_filterMap_le ..).trans_eq len
    have trimmed := (erase_cost xs walk).trans (Nat.mul_le_mul_right _ xsle)
    have cut : packet.val.2≤p.steps.length := packet.property.2.2.le.trans (kept.2.2.length_le.trans xsle)
    change trim.ops≤p.steps.length*(G.nV+1) at trimmed
    change 8*p.steps.length+trim.ops+4*packet.val.2+1≤_
    nlinarith only [trimmed,cut]

private def readMany (limit : ℕ) (width : limit=(H G rows).nE) (locality : Local G rows) (down : Down G rows) (correct : down=Vector.ofFn (contract G rows))
    (roots : Roots G) (valid : roots=owners G) :
    Counts (Pad.graph (H G rows)) → Work (Counts G)
  | [] => ⟨[],0⟩
  | (p,w)::rest =>
    let one := (readOne G rows limit width locality down correct roots valid p).val
    let more := readMany limit width locality down correct roots valid rest
    ⟨(one.value.map fun q => (q,w))++more.value,one.ops+more.ops⟩

private theorem many_eq (limit : ℕ) (width : limit=(H G rows).nE) (L : Local G rows) (down : Down G rows) (d : down=Vector.ofFn (contract G rows))
    (roots : Roots G) (h : roots=owners G) (ps : Counts (Pad.graph (H G rows))) :
    (readMany G rows limit width L down d roots h ps).value =
      BoundedReduction.copyCounts (fun q => (readPacket G rows L q).val) (PadRead.counts (H G rows) ps) := by
  induction ps with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨p,w⟩ := z
    simp only [readMany,(readOne G rows limit width L down d roots h p).property.1,ih,
      BoundedReduction.copyCounts,PadRead.counts,List.map_cons,List.flatMap_cons]

private theorem many_le (limit : ℕ) (width : limit=(H G rows).nE) (L : Local G rows) (down : Down G rows) (d : down=Vector.ofFn (contract G rows))
    (roots : Roots G) (h : roots=owners G) (ps : Counts (Pad.graph (H G rows))) :
    (readMany G rows limit width L down d roots h ps).ops≤(G.nV+16)*stepSum ps+ps.length := by
  induction ps with
  | nil => simp [readMany,stepSum]
  | cons z zs ih =>
    obtain ⟨p,w⟩ := z
    simp only [readMany,stepSum,List.map_cons,List.sum_cons,List.length_cons]
    exact (Nat.add_le_add (readOne G rows limit width L down d roots h p).property.2 ih).trans_eq (by dsimp only [stepSum];ring)

variable {G rows}
private def recoverUsing (G : Network n m) (rows : List (Row G)) (L : Local G rows)
    (width : ℕ) (sizeEq : width=(H G rows).nE)
    (ps : Counts (Pad.graph (H G rows))) : Work (Counts G) :=
  let roots := ownerTable G
  let down := Vector.ofFn (contract G rows)
  let answer := readMany G rows width sizeEq L down rfl roots.value rfl ps
  ⟨answer.value,roots.ops+(H G rows).nV*(16+2*rows.length)+answer.ops⟩

/-- An outer caller may already hold the table of greedy turns it used to
construct this child. Use that very table in every vertex lookup. -/
def recoverRowsWithWork (G : Network n m) (ps : Counts G) (rows : List (Row G)) (built : rows=compactRows G ps)
    (width : ℕ) (sizeEq : width=(H G rows).nE) (answer : Counts (Pad.graph (network G rows))) : Work (Counts G) :=
  recoverUsing G rows (built ▸ compact_local G ps) width sizeEq answer

theorem recoverRows_at_width (G : Network n m) (ps : Counts G) (rows : List (Row G))
    (built : rows=compactRows G ps) (width : ℕ) (sizeEq : width=(H G rows).nE)
    (answer : Counts (Pad.graph (network G rows))) :
    recoverRowsWithWork G ps rows built width sizeEq answer=
      recoverRowsWithWork G ps rows built (H G rows).nE rfl answer := by subst width;rfl

def recoverCompactWithWork (G : Network n m) (ps : Counts G)
    (answer : Counts (Pad.graph (network G (compactRows G ps)))) : Work (Counts G) :=
  recoverUsing G (compactRows G ps) (compact_local G ps) _ rfl answer

theorem recoverCompactWithWork_eq (G : Network n m) (ps : Counts G)
    (answer : Counts (Pad.graph (network G (compactRows G ps)))) :
    (recoverCompactWithWork G ps answer).value=recoverCompact G ps answer :=
  many_eq .. 

private theorem pad_step_count (T : Network n m) (ps : Counts (Pad.graph T)) :
    stepSum (PadRead.counts T ps)=stepSum ps := by
  induction ps with
  | nil => rfl
  | cons z zs ih =>
    change (PadRead.route T z.1).steps.length+stepSum (PadRead.counts T zs)=z.1.steps.length+stepSum zs
    rw [ih]
    exact congrArg (·+stepSum zs) (by simpa only [List.length_map] using congrArg List.length (PadRead.route_steps T z.1))

set_option maxHeartbeats 1000000 in
theorem recoverCompactWithWork_ops (G : Network n m) (ps : Counts G) (hk : 0<k)
    (answer : Counts (Pad.graph (network G (compactRows G ps))))
    (positive : ∀ z∈answer,0<z.2)
    (fit : Feasible _ (Pad.cap (network G (compactRows G ps))) (interpret k answer)) :
    let H := network G (compactRows G ps)
    (recoverCompactWithWork G ps answer).ops≤
      G.nV*(n+m)+H.nV*(16+2*(compactRows G ps).length)+(G.nV+17)*(k*H.nE) := by
  let rows := compactRows G ps
  let H := network G rows
  let q := PadRead.counts H answer
  have qpos : ∀ z∈q,0<z.2 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact positive a ha
  have qfit : Feasible H (fun _ => 1) (interpret k q) := by
    refine ⟨nonneg_interpret _ _,fun e => ?_⟩
    have cap := fit.2 (Pad.num H (.inl e))
    change load (interpret k answer) (Pad.num H (.inl e))≤(Pad.cap H (Pad.num H (.inl e)):ℝ) at cap
    simpa only [q,RawPaths.load_interpret,PadRead.load_eq,Pad.cap,Equiv.symm_apply_apply] using cap
  obtain ⟨rc,steps⟩ := step_volume hk q qpos qfit
  have same : stepSum q=stepSum answer := pad_step_count H answer
  have count : answer.length=q.length := by simp only [q,PadRead.counts,List.length_map]
  rw [same] at rc steps
  have volume := many_le G rows H.nE rfl (compact_local G ps) (Vector.ofFn (contract G rows)) rfl (owners G) rfl answer
  have out := volume.trans (Nat.add_le_add (Nat.mul_le_mul_left _ steps) (count.le.trans (rc.trans steps)))
  exact Nat.add_le_add (Nat.add_le_add_right (owner_table_ops G) _) (out.trans_eq (by ring))

end Multiflow.DoubleClique.StockLanes
