import Multiflow.Algorithm.PathRecovery.DoubleCliquePairRowsRead
import Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery

/-! Strip all positive loops and suppress an ordinary pair of unit arms. The
new physical chord expands through the two saved original edge IDs. The
same doubled optimal value is retained, independently of its label witness. -/
namespace Multiflow.DoubleClique.Island.TwoArmSmooth
open EdgePriceQuery ForkValueScan PairRowsRead GeneratorAssembly OptimizedPricing
open private incident mem_incident distinct from Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV}

/-- Build one array, used by all subsequent degree and path accesses. -/
def strip (G : Network n m) (c : Fin G.nE→ℕ) : Fin G.nE→ℕ :=
  let a := Vector.ofFn (fun e => if (G.edge e).1=(G.edge e).2 then 0 else c e)
  fun j => a[j.val]

private theorem strip_eq (j : Fin G.nE) : strip G c j=if (G.edge j).1=(G.edge j).2 then 0 else c j := by simp [strip]

theorem strip_le (i : Fin G.nE) : strip G c i≤c i := by rw [strip_eq]; split <;> omega

theorem strip_loopless : PhysicalForks.Loopless G (strip G c) := by
  intro x j pos eq
  rw [strip_eq,eq] at pos
  simp at pos

private theorem strip_pin (f : Pinned G) : pinnedCost (strip G c) f=pinnedCost c f := by
  unfold pinnedCost dualCost
  apply Finset.sum_congr rfl
  intro i _
  rw [strip_eq]
  split
  · next eq => simp [lengthOf,eq,(siteDist_eq_zero _ _).mpr rfl]
  · rfl

theorem strip_optimal (hn : 0<n) (hm : 0<m) {F : Stock G} (opt : Optimal G (strip G c) F) : Optimal G c F := by
  obtain ⟨K,p,nn,cap,tight⟩ := pinned_minmax G hn hm (fun e => (strip G c e:ℝ)) (fun _ => Nat.cast_nonneg _)
  change value K = pinnedCost (strip G c) p at tight
  rw [strip_pin] at tight
  refine ⟨⟨opt.1.1,fun e => (opt.1.2 e).trans (Nat.cast_le.mpr (strip_le e))⟩,fun J fit => ?_⟩
  exact (weakDuality (pinned_admissible p.val p.property) fit).trans (tight.symm.le.trans (opt.2 K ⟨nn,cap⟩))

private theorem strip_degrees (x : Fin G.nV) : degree G c x=degree G (strip G c) x+
    2*(∑ e,if G.edge e=(x,x) then c e else 0) := by
  unfold degree
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : (G.edge e).1=x <;> by_cases b : (G.edge e).2=x <;>
    by_cases same : (G.edge e).1=(G.edge e).2 <;> simp_all [strip_eq,Prod.ext_iff] <;> omega

theorem strip_degree_le (x : Fin G.nV) : degree G (strip G c) x≤degree G c x := by
  rw [strip_degrees (c:=c) x]; omega

theorem strip_even (eu : InnerEuler G c) : InnerEuler G (strip G c) := by
  intro x ord
  obtain ⟨d,h⟩ := eu x ord
  have eq := strip_degrees (c:=c) x
  let a := ∑ e,if G.edge e=(x,x) then c e else 0
  change degree G c x=degree G (strip G c) x+2*a at eq
  exact ⟨d-a,by omega⟩

private theorem degree_slots (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c) (x : Fin G.nV) :
    degree G c x=(incident G c x).length := by
  let es := (incident G c x).toFinset
  have mem (j) : j∈es ↔ 0<c j ∧ ((G.edge j).1=x ∨ (G.edge j).2=x) := by simp [es,mem_incident]
  have each (j : Fin G.nE) : (if (G.edge j).1=x then c j else 0)+(if (G.edge j).2=x then c j else 0)=
      if j∈es then 1 else 0 := by
    by_cases live : 0<c j
    · have one := (u j).antisymm live
      have bad : ¬((G.edge j).1=x ∧ (G.edge j).2=x) := fun h => free x j live (Prod.ext h.1 h.2)
      by_cases a : (G.edge j).1=x <;> by_cases b : (G.edge j).2=x <;> simp_all [mem]
    · have off := Nat.eq_zero_of_not_pos live
      simp [off,mem]
  unfold degree
  simp_rw [each]
  have eq : Finset.univ.filter (fun i => i∈es)=es := by ext j; simp
  rw [←Finset.card_filter,eq]
  exact List.toFinset_card_of_nodup (distinct G c x)

private def port (p : Fin 1 × Bool) : Fin 2 := if p.2 then 1 else 0
private theorem ports : Function.Bijective port := by decide +kernel

private def rows (t : Terminal n m) (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c)
    (x : Fin G.nV) (ord : ∀s,x≠G.terminal s) (two : (incident G c x).length=2) : ForkRows 1 G c x := by
  let es := incident G c x
  let index (p : Fin 1 × Bool) : Fin es.length := (port p).cast two.symm
  let arm (p) := es.get (index p)
  let next (p) := if (G.edge (arm p)).1=x then (G.edge (arm p)).2 else (G.edge (arm p)).1
  have mem (p) := (mem_incident G c x (arm p)).mp (es.get_mem (index p))
  refine ⟨⟨G.terminal t,(ord t).symm⟩,ord,⟨arm,fun p q eq => ports.1 (Fin.ext (congrArg
    (fun i : Fin es.length => i.val) ((distinct G c x).get_inj_iff.mp eq)))⟩,next,fun p => (u _).antisymm (mem p).1,?_,?_,?_⟩
  · intro p eq
    change next p=x at eq
    by_cases h : (G.edge (arm p)).1=x
    · exact (free x _ (mem p).1) (Prod.ext h (by simpa [next,h] using eq))
    · exact h (by simpa [next,h] using eq)
  · intro p
    by_cases h : (G.edge (arm p)).1=x
    · exact Or.inl (Prod.ext h (by simp [next,h]))
    · exact Or.inr (Prod.ext (by simp [next,h]) ((mem p).2.resolve_left h))
  · intro e pos inc
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp ((mem_incident G c x e).mpr ⟨pos,inc⟩)
    obtain ⟨p,h⟩ := ports.2 (j.cast two)
    exact ⟨p,(congrArg es.get (show index p=j from Fin.ext (congrArg (fun i : Fin 2 => i.val) h))).trans eq⟩

private def inspect (t : Terminal n m) (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c) (x : Fin G.nV) :
    Option (Σ v,ForkRows 1 G c v) :=
  if ord : ∀s,x≠G.terminal s then
    if two : (incident G c x).length=2 then some ⟨x,rows t u free x ord two⟩ else none
  else none

def find (t : Terminal n m) (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c) :=
  (List.finRange G.nV).findSome? (inspect t u free)

theorem find_stop (t : Terminal n m) (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c)
    (miss : find t u free=none) (x : Fin G.nV) (ord : ∀s,x≠G.terminal s) : degree G c x≠2 := by
  intro two
  have h := List.findSome?_eq_none_iff.mp miss x (List.mem_finRange x)
  have size := (degree_slots u free x).symm.trans two
  simp [inspect,ord,size] at h

variable (P : ForkRows 1 G c v)

/-- Assign the removed vertex the first tip's label. The price of its two
arms is exactly the child chord price, including a chord which is a loop. -/
private def extend (b : Pinned (graph P)) : Pinned G :=
  ⟨fun x => if x=v then b.val (P.neighbor (0,false)) else b.val x,
    fun s => by simp [(P.ordinary s).symm]; exact b.property s⟩

private theorem bills (b : Pinned (graph P)) : bill c (extend P b)=bill (cap P) b := by
  let f := extend P b
  let q (e : Fin G.nE) := edgeLength f e
  have each (e : Fin G.nE) : (if ForkRows.kept (v:=v) e then c e*q e else 0)=
      (if ForkRows.kept (v:=v) e then c e else 0)*edgeLength (G:=G) b e := by
    by_cases h : ForkRows.kept (v:=v) e
    · simp [h,q,f,extend,edgeLength,h.1,h.2]
    · simp [h]
  have spoke (i : Fin 1 × Bool) : q (P.arm i)=siteDist (b.val (P.neighbor (0,false))) (b.val (P.neighbor i)) := by
    rcases P.joined i with h|h
    · simp [q,f,extend,edgeLength,h,P.away]
    · simpa [q,f,extend,edgeLength,h,P.away] using siteDist_symm (b.val (P.neighbor i)) (b.val (P.neighbor (0,false)))
  have partition := P.sum_partition q
  simp_rw [each,spoke] at partition
  change (∑ e : Fin G.nE,c e*q e)=(∑ j : Fin (G.nE+1),cap P j*edgeLength (G:=graph P) b j)
  rw [←partition,Fin.sum_univ_add]
  simp [graph,cap,edgeLength,Fintype.sum_prod_type,Fintype.sum_bool,siteDist_eq_zero]

private theorem restriction_bound (a : Pinned G) : bill (cap P) (show Pinned (graph P) from a)≤bill c a := by
  let q (e : Fin G.nE) := edgeLength a e
  have each (e : Fin G.nE) : (if ForkRows.kept (v:=v) e then c e*q e else 0)=
      (if ForkRows.kept (v:=v) e then c e else 0)*q e := by split <;> simp_all
  have spoke (i : Fin 1 × Bool) : q (P.arm i)=siteDist (a.val v) (a.val (P.neighbor i)) := by
    rcases P.joined i with h|h
    · simp [q,edgeLength,h]
    · simpa [q,edgeLength,h] using siteDist_symm (a.val (P.neighbor i)) (a.val v)
  have partition := P.sum_partition q
  simp_rw [each,spoke] at partition
  change (∑ j : Fin (G.nE+1),cap P j*edgeLength (G:=graph P) a j)≤(∑ e : Fin G.nE,c e*q e)
  rw [←partition,Fin.sum_univ_add]
  simp only [graph,cap,Fin.addCases_left,Fin.addCases_right,edgeLength,one_mul,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_unique,q,Subsingleton.elim (default : Fin 1) 0]
  apply Nat.add_le_add_left
  exact (siteDist_triangle (a.val (P.neighbor (0,false))) (a.val v) (a.val (P.neighbor (0,true)))).trans_eq
    (by rw [siteDist_symm (a.val (P.neighbor (0,false))) (a.val v)]; omega)

theorem scalar (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H, ExactValue H (W H)) :
    W (graph P) (cap P)=W G c := by
  obtain ⟨a,ma,va⟩ := exactW G c
  obtain ⟨b,mb,vb⟩ := exactW (graph P) (cap P)
  rw [va,vb]
  exact (((minimum_iff _ _).mp mb a).trans (restriction_bound P a)).antisymm
    (((minimum_iff _ _).mp ma (extend P b)).trans_eq (bills P b))

theorem volume : (∑ j,cap P j)+1=∑ e,c e := by
  have h := P.sum_partition (fun _ => 1)
  change (∑ j : Fin (G.nE+1),cap P j)+1=_
  rw [Fin.sum_univ_add]
  simpa [cap,Nat.mul_one,Fintype.sum_prod_type,Fintype.sum_bool] using h

theorem unit (u : ∀ i,c i≤1) (j : Fin (graph P).nE) : cap P j≤1 := by
  refine Fin.addCases (fun e => ?_) (fun i => ?_) j
  · simp only [cap,Fin.addCases_left]; split <;> first | exact u _ | decide
  · simp [cap]

def recover (hn : 0<n) (hm : 0<m) (a : {rows : Counts (graph P) // Optimal _ (cap P) (interpret k rows)}) :
    {ps : Counts G // Optimal G c (interpret k ps)} :=
  PairRowsRead.recover P (fun H => BoundedQuery.value (G:=H) hn hm) (fun _ => BoundedQuery.exact_value hn hm)
    (fun H => pinned_minmax H hn hm) (scalar P _ (fun _ => BoundedQuery.exact_value hn hm)) a.val a.property


theorem strip_scalar (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H, ExactValue H (W H)) :
    W G (strip G c)=W G c := by
  have eq (f : Pinned G) : bill (strip G c) f=bill c f := by
    have cast : (bill (strip G c) f:ℝ)=(bill c f:ℝ) := by rw [bill_cast,bill_cast,strip_pin]
    exact_mod_cast cast
  obtain ⟨a,ma,va⟩ := exactW G c
  obtain ⟨b,mb,vb⟩ := exactW G (strip G c)
  rw [va,vb]
  exact (((minimum_iff _ _).mp mb a).trans_eq (eq a)).antisymm (((minimum_iff _ _).mp ma b).trans_eq (eq b).symm)

private def scan {α β : Type} (f : α → Option β) : List α → Option β × ℕ
  | [] => (none,0)
  | x::xs => match f x with
    | some a => (some a,1)
    | none => let more := scan f xs; (more.1,1+more.2)

private theorem scan_spec {α β : Type} (f : α → Option β) (xs : List α) :
    (scan f xs).1=xs.findSome? f ∧ (scan f xs).2≤xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih => cases a : f x <;> simp [scan,List.findSome?,a,ih.1] <;> omega

/-- Charge each visited vertex's terminal comparisons, live incident-slot
scan, and two endpoint reads. A matched vertex ends the scan immediately. -/
def inspectWithWork (t : Terminal n m) (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c) :=
  let found := scan (inspect t u free) (List.finRange G.nV)
  (found.1,found.2*(n+m+4*G.nE+8))

theorem inspect_value (t : Terminal n m) (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c) :
    (inspectWithWork t u free).1=find t u free := (scan_spec _ _).1

theorem inspect_ops (t : Terminal n m) (u : ∀i,c i≤1) (free : PhysicalForks.Loopless G c) :
    (inspectWithWork t u free).2≤G.nV*(n+m+4*G.nE+8) :=
  Nat.mul_le_mul_right _ ((scan_spec _ _).2.trans_eq List.length_finRange)

end Multiflow.DoubleClique.Island.TwoArmSmooth
