import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse
import Multiflow.Results.FixedDemands.DoubleTriangleCountWork
import Multiflow.Results.FixedDemands.DoubleTriangleMetricRead
import Multiflow.Results.FixedDemands.DoubleTriangleRouteRead
import Multiflow.Results.Fractionality.ReleaseCorollaries

/-! Turn the integer numerators of a successful six-demand metric solve
into a short path table on the original physical edges. Real-valued
arguments below certify the conversion; the returned data use naturals. -/
namespace Multiflow.DoubleTrianglePhysicalRouting

open DoubleClique DoubleClique.GeneratorAssembly
open AlgorithmFlow AlgorithmArithmetic.Repack
open private count_div count_load from Multiflow.Optimization.Pricing.AlgorithmArithmeticRepack

private abbrev FreeCounts (H : Instance) := List (Gamma.FreeRoute H × ℕ)

private def oriented {H : Instance} (xs : Counts (Triangle.network H)) : FreeCounts H :=
  xs.map fun z => ((DoubleTriangleMetricRead.free z.1).val,z.2)

private noncomputable def normalize {H : Instance} (k : ℕ) (xs : FreeCounts H) : Gamma.FreeStock H :=
  xs.map fun z => (z.1,(z.2:ℝ)/k)

private def sameCounts {H : Instance} : FreeCounts H → NatStock H
  | [] => []
  | (.same p,w)::xs => (p,w)::sameCounts xs
  | (.cross _,_)::xs => sameCounts xs

private theorem free_spec {H : Instance} (k : ℕ) (xs : Counts (Triangle.network H)) :
    (∀ z∈normalize k (oriented xs),0≤z.2) ∧
    (∀ e,Gamma.freeLoad (normalize k (oriented xs)) e=load (interpret k xs) e) ∧
    Gamma.objective (normalize k (oriented xs))=2*value (interpret k xs) := by
  constructor
  · intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  induction xs with
  | nil => simp [normalize,oriented,interpret,Gamma.freeLoad,load,Gamma.objective,value]
  | cons a xs ih =>
    obtain ⟨p,w⟩ := a
    let r := (DoubleTriangleMetricRead.free p).val
    have reward : r.reward=2*dist p.src p.dst := (DoubleTriangleMetricRead.free p).property.1
    have edges (e) : r.uses e=p.uses e := (DoubleTriangleMetricRead.free p).property.2 e
    constructor
    · intro e
      change (if r.uses e then (w:ℝ)/k else 0)+Gamma.freeLoad (normalize k (oriented xs)) e =
        (if p.uses e then (w:ℝ)/k else 0)+load (interpret k xs) e
      rw [edges,ih.1]
    · change (w:ℝ)/k*(r.reward:ℝ)+Gamma.objective (normalize k (oriented xs)) =
        2*((dist p.src p.dst:ℝ)*((w:ℝ)/k)+value (interpret k xs))
      rw [reward,ih.2,Nat.cast_mul,Nat.cast_ofNat]
      ring

private theorem normalize_same {H : Instance} {k : ℕ} (pos : 0<k) (xs : FreeCounts H)
    (keep : Multiflow.Route H → Bool) :
    ((Stock.weightWhere (sameCounts xs) keep : ℕ):ℝ) =
      (k:ℝ)*Stock.weightWhere (Gamma.samePart (normalize k xs)) keep := by
  have nz : (k:ℝ)≠0 := by exact_mod_cast pos.ne'
  induction xs with
  | nil => simp [sameCounts,normalize,Gamma.samePart,Stock.weightWhere]
  | cons row xs ih =>
    obtain ⟨r,w⟩ := row
    cases r with
    | cross p => exact ih
    | same p =>
      cases h : keep p <;>
        simp only [sameCounts,normalize,List.map_cons,Gamma.samePart,Stock.weightWhere,h,
          Bool.false_eq_true,if_false,if_true,zero_add,Nat.cast_add,mul_add] at *
      · exact ih
      · rw [ih]
        field_simp

/-- Read the prescribed numerators without solving another metric problem.
An orientation can reverse a path but retains its physical edges. The
saturated private terminals certify that dropping cross-bank rows preserves
all six required amounts. -/
def originalRows {G : Instance} (xs : Counts (Triangle.network (Stems.attach G))) : NatStock G :=
  (DoubleTriangleRouteRead.stock (sameCounts (oriented xs))).1

/-- Orient each metric row once; keep and strip the two private stems
only for a same-bank row. The count covers the branch, the reversing
scan where needed, the index tests in the stem reader and emitting the
result. -/
def readOriginal {G : Instance} : Counts (Triangle.network (Stems.attach G)) →
    AlgorithmArithmeticSparse.Work (NatStock G)
  | [] => ⟨[],0⟩
  | (p,w)::rest =>
    let read := DoubleTriangleMetricRead.inspect p
    let tail := readOriginal rest
    let base := 12+6*read.reverseSteps
    match read.answer.val with
    | .same q =>
      let r := DoubleTriangleRouteRead.route q
      ⟨(r.1,w)::tail.value,base+5*r.2+tail.ops⟩
    | .cross _ => ⟨tail.value,base+tail.ops⟩

theorem readOriginal_spec {G : Instance} (xs : Counts (Triangle.network (Stems.attach G))) :
    (readOriginal xs).value=originalRows xs ∧ (readOriginal xs).value.length≤xs.length ∧
    (readOriginal xs).ops≤(16*G.nE+58)*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,by rfl,by simp [readOriginal]⟩
  | cons pair xs ih =>
    obtain ⟨p,w⟩ := pair
    have rev := DoubleTriangleMetricRead.reverse_bound p
    change (DoubleTriangleMetricRead.inspect p).reverseSteps ≤ G.nE+6 at rev
    cases h : (DoubleTriangleMetricRead.inspect p).answer.val with
    | cross q =>
      simp only [readOriginal,originalRows,oriented,List.map_cons,DoubleTriangleMetricRead.free,h,
        sameCounts, List.length_cons,Nat.mul_succ] at *
      exact ⟨ih.1,by omega,by omega⟩
    | same q =>
      have len := AlgorithmArithmetic.Repack.routeArcs_length (Stems.project q)
      simp only [AlgorithmArithmetic.Repack.routeArcs,List.length_map] at len
      have strip := (DoubleTriangleRouteRead.route_spec q).2
      simp only [readOriginal,originalRows,oriented,List.map_cons,DoubleTriangleMetricRead.free,h,
        sameCounts,DoubleTriangleRouteRead.stock,List.length_cons,Nat.mul_succ] at *
      exact ⟨congrArg (List.cons ((DoubleTriangleRouteRead.route q).1,w)) ih.1,by omega,by omega⟩

theorem originalRows_spec {G : Instance} {k : ℕ} (pos : 0<k)
    (xs : Counts (Triangle.network (Stems.attach G)))
    (opt : Optimal _ (Stems.attach G).capacity (interpret k xs)) (hit : Triangle.fixedCheck G k xs=true) :
    (∀ j,(originalRows xs).amount j=k*G.demand j) ∧
    (∀ e,(originalRows xs).load e≤k*G.capacity e) := by
  let rows := oriented xs
  let F := normalize k rows
  let A := sameCounts rows
  obtain ⟨nonneg,edges,reward⟩ := free_spec k xs
  have valid : Gamma.FreeValid (fun e => ((Stems.attach G).capacity e:ℝ)) F :=
    ⟨nonneg,fun e => (edges e).le.trans (opt.1.2 e)⟩
  have feasible := (Triangle.fixedCheck_iff G pos xs opt).1 hit
  have enough := (Triangle.fixed_feasible_iff_metric_optimum G _ opt).1 feasible
  have score : Gamma.prescribedTarget (fun j => (G.demand j:ℝ)) ≤ Gamma.objective F :=
    enough.trans_eq reward.symm
  obtain ⟨_,quota,uses⟩ := Gamma.recover_samePart (Gamma.privateStem_caps G) F valid score
  have strip := DoubleTriangleRouteRead.stock_spec A
  constructor
  · intro j
    change (DoubleTriangleRouteRead.stock A).1.amount j=_
    rw [strip.1]
    have h : (A.amount j:ℝ)=(k:ℝ)*(Gamma.samePart F).amount j :=
      normalize_same pos rows (fun p => decide (p.commodity=j))
    rw [quota] at h
    exact_mod_cast h
  · intro e
    change (DoubleTriangleRouteRead.stock A).1.load e≤_
    rw [strip.2.1]
    let old := Stems.old (n:=G.nE) e
    have h : (A.load old:ℝ)=(k:ℝ)*(Gamma.samePart F).load old :=
      normalize_same pos rows (fun p => p.uses old)
    rw [uses] at h
    have bound := h.le.trans (mul_le_mul_of_nonneg_left (valid.2 old) (Nat.cast_nonneg k))
    change (A.load (Stems.old e):ℝ)≤(k:ℝ)*((Stems.attach G).capacity (Stems.old e):ℝ) at bound
    rw [Stems.cap_old] at bound
    exact_mod_cast bound

/-- Materialise the six pairs of directed arc counts in a vector indexed
by original edge. Each cell retains the charge incurred reading its rows. -/
def directed {G : Instance} {k : ℕ} (pos : 0<k) (P : NatStock G)
    (amount : ∀j,P.amount j=k*G.demand j) (capacity : ∀e,P.load e≤k*G.capacity e) :
    AlgorithmArithmeticSparse.Work {f : ArcPoint G // f.denominator=k} := by
  let table := DoubleTriangleCountWork.table P
  have lookup := DoubleTriangleCountWork.table_lookup P
  let point : ArcPoint G := {
    denominator := k
    positive := pos
    numerator := table.get
    balance := fun j v => by simp only [table,lookup]; rw [count_div,amount]
    capacity := fun e => by simp only [table,lookup]; exact (count_load P e).le.trans (capacity e) }
  exact ⟨⟨point,rfl⟩,table.ops⟩

def prepareOriginal {G : Instance} {k : ℕ} (pos : 0<k)
    (xs : Counts (Triangle.network (Stems.attach G)))
    (opt : Optimal _ (Stems.attach G).capacity (interpret k xs)) (hit : Triangle.fixedCheck G k xs=true) :
    AlgorithmArithmeticSparse.Work {point : ArcPoint G // point.denominator=k} := by
  let rows := readOriginal xs
  have ready := originalRows_spec pos xs opt hit
  have eq := (readOriginal_spec xs).1
  let f := directed pos rows.value (by rw [show rows.value=originalRows xs from eq]; exact ready.1)
    (by rw [show rows.value=originalRows xs from eq]; exact ready.2)
  exact ⟨f.value,rows.ops+f.ops⟩

theorem prepareOriginal_bound {G : Instance} {k : ℕ} (pos : 0<k)
    (xs : Counts (Triangle.network (Stems.attach G)))
    (opt : Optimal _ (Stems.attach G).capacity (interpret k xs)) (hit : Triangle.fixedCheck G k xs=true) :
    (prepareOriginal pos xs opt hit).ops ≤ (16*G.nE+58)*xs.length+
      6*(G.nE*(2*((4*G.nE+2)*xs.length)+4)+2) := by
  have data := readOriginal_spec xs
  have tab := DoubleTriangleCountWork.table_bound (readOriginal xs).value
  apply Nat.add_le_add data.2.2
  apply tab.trans
  gcongr
  exact data.2.1

/-- Decomposing the tabulated directed counts gives the prescribed stock
with a number of records independent of the numerator magnitudes. -/
def shortRows {G : Instance} {k : ℕ} (pos : 0<k) (P : NatStock G)
    (amount : ∀j,P.amount j=k*G.demand j) (capacity : ∀e,P.load e≤k*G.capacity e) :
    {F : NatStock G // (∀j,F.amount j=k*G.demand j) ∧
      (∀e,F.load e≤k*G.capacity e) ∧ F.length≤12*G.nE} := by
  let f := (directed pos P amount capacity).value
  exact ⟨scaled G f.val,by simpa only [←f.property] using all_amount G f.val,
    by simpa only [←f.property] using all_load G f.val,
    by simpa only [AlgorithmFlow.stock,List.length_map] using stock_length G f.val⟩

/-- An executable recovery from the very numerator table that passed the
integer test. The length counts physical path records before multiplicities
are expanded. -/
def recover {G : Instance} {k : ℕ} (pos : 0<k) (xs : Counts (Triangle.network (Stems.attach G)))
    (opt : Optimal _ (Stems.attach G).capacity (interpret k xs)) (hit : Triangle.fixedCheck G k xs=true) :
    {F : NatStock G // (∀j,F.amount j=k*G.demand j) ∧
      (∀e,F.load e≤k*G.capacity e) ∧ F.length≤12*G.nE} :=
  let ok := originalRows_spec pos xs opt hit
  shortRows pos (originalRows xs) ok.1 ok.2

end Multiflow.DoubleTrianglePhysicalRouting
