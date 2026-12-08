import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchPhase
import Multiflow.Results.Fractionality.DoubleCliqueScaling

/-! A unit whose two colors each carry half on every rational optimal
grid is strictly priced. Scaling a rational optimum of the single-edge
perturbation recovers a rational-grid slack witness on every zero price. -/
namespace Multiflow.DoubleClique.Island.FrozenColorCache
open EdgePriceQuery OptimizedPricing CornerColorLedger
open private grid_max from Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagValue
open private scale_nonneg from Multiflow.Results.Fractionality.DoubleCliqueScaling
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

theorem rational_slack (hn : 0<n) (hm : 0<m) (e : Fin G.nE) (live : 0<c e)
    (zero : cutLength c e=0) :
    ∃ k,0<k ∧ ∃ J : Stock G,Optimal G c J ∧ OnGrid k J ∧ load J e≤(c e:ℝ)-1/5 := by
  let d := EdgePriceQuery.probe c e
  let W := BoundedQuery.value (G:=G) hn hm
  let g := BoundedQuery.labels (G:=G) hn hm d
  have gm : g∈minimizers G d := BoundedQuery.labels_minimize hn hm d
  have oracle : ExactValue G W := BoundedQuery.exact_value hn hm
  have old := (readPrice_correct W oracle c e live gm).1
  have ge : edgeLength g e=0 := (siteDist_eq_zero _ _).mpr (((cutLength_zero_iff c e).mp zero) g old)
  have oldPrice : W c=bill c g := by
    obtain ⟨f,cheap,price⟩ := oracle c
    exact price.trans (((minimum_iff c f).mp cheap g).antisymm ((minimum_iff c g).mp old f))
  have newPrice : W d=bill d g := by
    obtain ⟨f,cheap,price⟩ := oracle d
    exact price.trans (((minimum_iff d f).mp cheap g).antisymm ((minimum_iff d g).mp gm f))
  have bills := probe_bill c e live g
  have ratio : W d=5*W c := by rw [newPrice,oldPrice];simpa only [ge,Nat.add_zero] using bills
  obtain ⟨k,hk,F,fit,grid,score⟩ := grid_max G hn hm d
  let J := scale (1/5) F
  have valid : Feasible G c J := by
    refine ⟨scale_nonneg (by norm_num) fit.1,fun j => ?_⟩
    have cap : d j≤5*c j := by unfold d probe;split <;> omega
    have h : load F j≤(5*(c j):ℕ) := (fit.2 j).trans (by exact_mod_cast cap)
    rw [show J=scale (1/5) F from rfl,load_scale];push_cast at h;linarith
  have five : (W d:ℝ)=5*(W c:ℝ) := by exact_mod_cast ratio
  change (W d:ℝ)=2*value F at score
  have cost : (W c:ℝ)=2*value J := by rw [show J=scale (1/5) F from rfl,value_scale];linarith
  refine ⟨5*k,by omega,J,⟨valid,fun Y feasible => ?_⟩,?_,?_⟩
  · have bounded := (BoundedQuery.physical_optimum (G:=G) hn hm c).2 Y feasible
    change 2*value Y≤(W c:ℝ) at bounded
    rw [cost] at bounded;linarith
  · intro x mem
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mem
    obtain ⟨z,hz⟩ := grid y my
    refine ⟨z,?_⟩
    change ((5*k:ℕ):ℝ)*(1/5*y.2)=_
    rw [←hz];push_cast;ring
  · have cap : d e+1=5*c e := by simp [d,probe];omega
    have eq : (d e:ℝ)+1=5*(c e:ℝ) := by exact_mod_cast cap
    have fe := fit.2 e
    rw [show J=scale (1/5) F from rfl,load_scale];linarith

theorem positive (hn : 0<n) (hm : 0<m) (e : Fin G.nE) (one : c e=1) (frozen : Frozen c e) :
    0<cutLength c e := by
  by_contra! zero
  obtain ⟨k,hk,J,opt,grid,slack⟩ := rational_slack (c:=c) hn hm e (by omega) (by omega)
  have both := tagColorLoad_add J e (fun p => terminalBlue p.src)
  change traffic J e (some false)+traffic J e (some true)=load J e at both
  rw [frozen k hk J opt grid false,frozen k hk J opt grid true] at both
  rw [one,Nat.cast_one] at slack
  linarith

/-- An archived old ID can lose its positive price only when its physical
unit has disappeared. This applies after either kind of certified edit. -/
theorem archived_live (hn : 0<n) (hm : 0<m) (a : FrozenEdgeArchive.Archive G c) (unit : ∀e,c e≤1)
    (j : Fin G.nE) (mem : j.val∈a.ids) (live : 0<c j) : 0<cutLength c j :=
  positive hn hm j ((unit j).antisymm live) (a.sound j mem live)

open FrozenBatchSelector FrozenBatchPhase FrozenEdgeArchive PersistentForkLoop
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork

theorem no_retirement {hn : 2≤n} {hm : 2≤m} {o : Output n m} {U : Finset (Fin o.graph.nE)} {S : ℕ}
    (x : Result hn hm o U S) (eligible : ∀j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1)
    (eu : InnerEuler o.graph o.capacity)
    (zero : ∀j,IsOrdinaryEdge o.graph j → 0<o.capacity j → cutLength o.capacity j=0) :
    x.retired=∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro j mem
  obtain ⟨ord,one⟩ := eligible j (x.inSet mem)
  exact (positive (by omega : 0<n) (by omega : 0<m) j one (x.safe j mem eu)).ne'
    (zero j ord (one ▸ Nat.zero_lt_one))

theorem clean_read (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀j,o.capacity j≤1) (eu : InnerEuler o.graph o.capacity)
    (a : Archive o.graph o.capacity) (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S)
    (zero : ∀j,IsOrdinaryEdge o.graph j → 0<o.capacity j → cutLength o.capacity j=0) :
    let out := read hn hm o unit eu a S room
    out.next.ids=a.ids ∧ out.batches≤1 ∧ out.ops≤visitBudget S+setupBudget S := by
  let owners := SparseNewton.Prepared.ownerTable o.graph
  let es := (ordinaryList o.graph owners.value).toFinset
  let U := es.filter fun j => o.capacity j=1 ∧ j.val∉a.ids
  have eligible (j) (h : j∈U) : IsOrdinaryEdge o.graph j ∧ o.capacity j=1 := by
    have hi := Finset.mem_filter.mp h
    exact ⟨(ordinaryList_spec j).mp (List.mem_toFinset.mp hi.1),hi.2.1⟩
  let got := select hn hm o unit S room U eligible
  have none := no_retirement got eligible eu zero
  let out := read hn hm o unit eu a S room
  have same : out.next.ids=a.ids := by
    change a.ids ∪ got.retired.image Fin.val=a.ids
    simp [none]
  have count := out.credits
  rw [same] at count
  have once : out.batches≤1 := by omega
  exact ⟨same,once,out.paid.trans (Nat.add_le_add_right ((Nat.mul_le_mul_right _ once).trans_eq (Nat.one_mul _)) _)⟩

end Multiflow.DoubleClique.Island.FrozenColorCache
