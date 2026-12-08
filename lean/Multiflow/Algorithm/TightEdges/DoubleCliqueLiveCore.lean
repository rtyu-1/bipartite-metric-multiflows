import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
import Multiflow.Existence.Bridges.DoubleCliqueBridgeCompact
import Multiflow.Algorithm.PathRecovery.DoubleCliquePositiveCounts
import Mathlib.Data.List.NodupEquivFin

/-! Compact all positive physical slots and all incident vertices, retaining
isolated true terminals. The arrays preserve the individual identities of
parallel edges and allow original routes to be read back by table lookup. -/
namespace Multiflow.DoubleClique.Island.LiveCore
open GeneratorAssembly OptimizedPricing.SparseNewton.Prepared AlgorithmArithmeticSparse
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- Every retained vertex is a terminal or is incident to a retained edge. -/
structure View (G : Network n m) (c : Fin G.nE→ℕ) where
  graph : Network n m
  vertex : Fin graph.nV ↪ Fin G.nV
  edge : Fin graph.nE ↪ Fin G.nE
  endpoints : ∀ j, Prod.map vertex vertex (graph.edge j) = G.edge (edge j)
  terminal : ∀ t, vertex (graph.terminal t)=G.terminal t
  pos : ∀ j, 0<c (edge j)
  cover : ∀ i, 0<c i → ∃ j,edge j=i
  live : ∀ x, (∃ t,vertex x=G.terminal t) ∨ ∃ i, 0<c i ∧ ((G.edge i).1=vertex x ∨ (G.edge i).2=vertex x)

private def select {α : Type} (test : α → Work Bool) : List α → Work (List α)
  | [] => ⟨[],0⟩
  | x::xs => let now := test x; let tail := select test xs
             ⟨if now.value then x::tail.value else tail.value,now.ops+1+tail.ops⟩

private theorem select_spec {α : Type} (test : α → Work Bool) (xs : List α) {B : ℕ}
    (bound : ∀ x,(test x).ops≤B) :
    (select test xs).value=xs.filter (fun x => (test x).value) ∧
    (select test xs).ops≤xs.length*(B+1) := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    simp only [select,List.filter_cons,List.length_cons,Nat.succ_mul,ih.1]
    refine ⟨trivial,?_⟩
    have := bound x
    omega

private def incidence (G : Network n m) (v : Fin G.nV) : List (Fin G.nE) → Work Bool
  | [] => ⟨false,0⟩
  | e::es => if (G.edge e).1=v ∨ (G.edge e).2=v then ⟨true,2⟩
             else let tail := incidence G v es; ⟨tail.value,2+tail.ops⟩

private theorem incidence_spec (G : Network n m) (v : Fin G.nV) (es : List (Fin G.nE)) :
    ((incidence G v es).value=true ↔ ∃ e∈es,(G.edge e).1=v ∨ (G.edge e).2=v) ∧
    (incidence G v es).ops≤2*es.length := by
  induction es with
  | nil => simp [incidence]
  | cons e es ih =>
    by_cases h : (G.edge e).1=v ∨ (G.edge e).2=v
    · simp [incidence,h,List.exists_mem_cons]
    · simp [incidence,h,List.exists_mem_cons,ih.1]; omega

private def table {t : ℕ} (xs : List (Fin t)) := xs.toArray.toVector

private def slot {t : ℕ} (xs : List (Fin t)) (a : Fin xs.length) := (table xs)[a.val]

private theorem slot_eq {t : ℕ} (xs : List (Fin t)) (a : Fin xs.length) : slot xs a=xs.get a := by
  simp [slot,table]

def prepare (G : Network n m) (c : Fin G.nE→ℕ) : Work (View G c) := by
  let own := ownerTable G
  let eTest := fun e : Fin G.nE => (⟨decide (0<c e),1⟩ : Work Bool)
  let edges := select eTest (List.finRange G.nE)
  let es := edges.value
  have esdata := select_spec eTest (List.finRange G.nE) (B:=1) (fun _ => le_rfl)
  have ein (i : Fin G.nE) : i∈es ↔ 0<c i := by simp [es,edges,esdata.1,eTest]
  have en : es.Nodup := by rw [show es=_ from esdata.1]; exact (List.nodup_finRange _).filter _
  let vTest := fun v : Fin G.nV => if own.value[v.val].isSome then (⟨true,1⟩ : Work Bool)
    else let active := incidence G v es; ⟨active.value,1+active.ops⟩
  have vbound (v : Fin G.nV) : (vTest v).ops≤1+2*es.length := by
    dsimp only [vTest]; split <;> dsimp only
    · omega
    · exact Nat.add_le_add_left (incidence_spec G v es).2 _
  let verts := select vTest (List.finRange G.nV)
  let vs := verts.value
  have vsdata := select_spec vTest (List.finRange G.nV) vbound
  have vn : vs.Nodup := by rw [show vs=_ from vsdata.1]; exact (List.nodup_finRange _).filter _
  have vin (v : Fin G.nV) : v∈vs ↔ (∃ t,v=G.terminal t) ∨ ∃ e,0<c e ∧ ((G.edge e).1=v ∨ (G.edge e).2=v) := by
    simp only [vs,verts,vsdata.1,List.mem_filter,List.mem_finRange,true_and,vTest]
    cases h : own.value[v.val] with
    | none =>
      have no := (owner_none G v).mp h
      simp only [Option.isSome_none,Bool.false_eq_true,if_false]
      rw [(incidence_spec G v es).1]
      simp only [ein]
      exact or_iff_right (by rintro ⟨t,eq⟩; exact no ⟨t,eq.symm⟩) |>.symm
    | some t =>
      have eq := (owner_some G v t).mp h
      simp only [Option.isSome_some,if_true,true_iff]
      exact Or.inl ⟨t,eq.symm⟩
  let ve := vn.getEquiv vs
  let insert := fun (v : Fin G.nV) (h : v∈vs) => ve.symm ⟨v,h⟩
  let ea := table es
  let va := table vs
  let ei : Fin es.length ↪ Fin G.nE := ⟨fun j => ea[j.val],fun a b h => en.get_inj_iff.mp (by simpa only [slot_eq] using h)⟩
  let vi : Fin vs.length ↪ Fin G.nV := ⟨fun j => va[j.val],fun a b h => vn.get_inj_iff.mp (by simpa only [slot_eq] using h)⟩
  have inverse (v : Fin G.nV) (h : v∈vs) : vi (insert v h)=v :=
    (slot_eq vs _).trans (congrArg Subtype.val (ve.apply_symm_apply ⟨v,h⟩))
  have pos (j : Fin es.length) : 0<c (ei j) := (ein _).mp (by change slot es j ∈ es; rw [slot_eq]; exact es.get_mem _)
  let endpoints (j : Fin es.length) := (insert (G.edge (ei j)).1 ((vin _).mpr (.inr ⟨ei j,pos j,.inl rfl⟩)),
    insert (G.edge (ei j)).2 ((vin _).mpr (.inr ⟨ei j,pos j,.inr rfl⟩)))
  let etab := Vector.ofFn endpoints
  let terminals (t : Terminal n m) := insert (G.terminal t) ((vin _).mpr (.inl ⟨t,rfl⟩))
  let ts := Vector.ofFn (fun j : Fin (n+m) => terminals (finSumFinEquiv.symm j))
  let term := fun t : Terminal n m => ts[(finSumFinEquiv t).val]
  have termEq (t : Terminal n m) : term t=terminals t := by simp [term,ts]
  let H : Network n m := ⟨vs.length,es.length,(fun j => etab[j.val]),term,
    fun a b h => G.terminal_injective ((inverse _ _).symm.trans ((congrArg vi ((termEq _).symm.trans (h.trans (termEq _)))).trans (inverse _ _)))⟩
  refine ⟨⟨H,vi,ei,?_,fun t => (congrArg vi (termEq t)).trans (inverse _ _),pos,?_,?_⟩,
    own.ops+edges.ops+verts.ops+2*es.length*(vs.length+1)+(n+m)*(vs.length+1)⟩
  · intro j
    change Prod.map vi vi (Vector.ofFn endpoints)[j.val]=_
    simp [endpoints,inverse]
    rfl
  · intro i p
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp ((ein i).mpr p)
    exact ⟨j,(slot_eq es j).trans eq⟩
  · intro v
    exact (vin _).mp (by change slot vs v∈vs; rw [slot_eq]; exact vs.get_mem _)

/-- Terminal-owner preparation, actual eligibility scans, and the inverse
lookups used to construct the endpoint and terminal arrays. -/
theorem prepare_ops (G : Network n m) (c : Fin G.nE→ℕ) :
    (prepare G c).ops ≤ G.nV*(n+m)+2*G.nE+G.nV*(2+2*G.nE)+
      2*G.nE*(G.nV+1)+(n+m)*(G.nV+1) := by
  let eTest := fun e : Fin G.nE => (⟨decide (0<c e),1⟩ : Work Bool)
  let edges := select eTest (List.finRange G.nE)
  let es := edges.value
  let vTest := fun v : Fin G.nV => if (owners G)[v.val].isSome then (⟨true,1⟩ : Work Bool)
    else let a := incidence G v es; ⟨a.value,1+a.ops⟩
  let verts := select vTest (List.finRange G.nV)
  have esData := select_spec eTest (List.finRange G.nE) (B:=1) (fun _ => le_rfl)
  have eslen : es.length≤G.nE := by rw [show es=_ from esData.1]; simpa using (List.length_filter_le _ (List.finRange G.nE))
  have vsData := select_spec vTest (List.finRange G.nV) (B:=1+2*G.nE) (by
    intro v
    dsimp [vTest]; split <;> dsimp only
    · omega
    · have := (incidence_spec G v es).2; omega)
  have vslen : verts.value.length≤G.nV := by
    rw [show verts.value=_ from vsData.1]; simpa using (List.length_filter_le _ (List.finRange G.nV))
  have ec : edges.ops≤2*G.nE := by simpa [edges,Nat.mul_comm] using esData.2
  have vc : verts.ops≤G.nV*(2+2*G.nE) := by
    simpa only [List.length_finRange,show 1+2*G.nE+1=2+2*G.nE by omega] using vsData.2
  change (ownerTable G).ops+edges.ops+verts.ops+2*es.length*(verts.value.length+1)+(n+m)*(verts.value.length+1)≤_
  gcongr
  exact owner_table_ops G

namespace View
variable (T : View G c)

abbrev capacity (j : Fin T.graph.nE) := c (T.edge j)

private noncomputable def activeEquiv : Fin T.graph.nE ≃ {e : Fin G.nE // 0<c e} :=
  Equiv.ofBijective (fun j => ⟨T.edge j,T.pos j⟩) ⟨fun _ _ h => T.edge.injective (congrArg Subtype.val h),
    fun j => let ⟨i,h⟩ := T.cover j.val j.property; ⟨i,Subtype.ext h⟩⟩

theorem sum_live {α : Type*} [AddCommMonoid α] (f : Fin G.nE → α) (z : ∀ e,c e=0 → f e=0) :
    (∑ j : Fin T.graph.nE,f (T.edge j)) = ∑ e,f e := by
  classical
  let a := T.activeEquiv
  have active := a.sum_comp (fun j => f j.val)
  have dead (j : {e : Fin G.nE // ¬0<c e}) : f j.val=0 := z _ (Nat.eq_zero_of_not_pos j.property)
  exact active.trans (by simpa only [dead,Finset.sum_const_zero,add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun e => 0<c e) f)

theorem ordinary (v : Fin T.graph.nV) : CutParity.Ordinary T.graph v ↔ CutParity.Ordinary G (T.vertex v) := by
  refine ⟨fun h t eq => h t (T.vertex.injective (eq.trans (T.terminal t).symm)),?_⟩
  exact fun h t eq => h t ((congrArg T.vertex eq).trans (T.terminal t))

theorem degree_eq (v : Fin T.graph.nV) : degree T.graph T.capacity v = degree G c (T.vertex v) := by
  let f := fun i : Fin G.nE => (if (G.edge i).1=T.vertex v then c i else 0)+(if (G.edge i).2=T.vertex v then c i else 0)
  apply (Finset.sum_congr rfl (g:=fun j => f (T.edge j)) ?_).trans (T.sum_live f (by intro e h; simp [f,h]))
  intro i _
  have a := congrArg Prod.fst (T.endpoints i)
  have b := congrArg Prod.snd (T.endpoints i)
  change T.vertex (T.graph.edge i).1=(G.edge (T.edge i)).1 at a
  change T.vertex (T.graph.edge i).2=(G.edge (T.edge i)).2 at b
  simp only [f,←a,←b,EmbeddingLike.apply_eq_iff_eq,capacity]

/-- On unit inputs every retained edge is exactly one. The only permitted
ordinary degree outside the compact graph is zero. -/
theorem normal (unit : ∀ i,c i≤1) (degrees : ∀ v,CutParity.Ordinary G v → degree G c v=0 ∨ degree G c v=4) :
    UnitFour T.graph T.capacity ∧ ∀ j,T.capacity j=1 := by
  refine ⟨⟨fun e => unit _,fun v ord => ?_⟩,fun j => (unit _).antisymm (T.pos j)⟩
  have old := (T.ordinary v).mp ord
  obtain ht|⟨i,pos,inc⟩ := T.live v
  · obtain ⟨t,eq⟩ := ht; exact (old t eq).elim
  · open BridgeRouting in
    have gain : 0<degree G c (T.vertex v) := by
      unfold degree
      apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun e : Fin G.nE =>
        (if (G.edge e).1=T.vertex v then c e else 0)+(if (G.edge e).2=T.vertex v then c e else 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      rcases inc with h|h <;> simp [h] <;> omega
    rw [T.degree_eq]
    exact (degrees _ old).resolve_left gain.ne'

private theorem walk (xs : List (Fin T.graph.nE × Fin T.graph.nV)) {u v}
    (w : T.graph.WalksTo u xs v) : G.WalksTo (T.vertex u) (xs.map (Prod.map T.edge T.vertex)) (T.vertex v) := by
  induction xs generalizing u with
  | nil => exact congrArg T.vertex w
  | cons x xs ih =>
    refine ⟨?_,ih w.2⟩
    rcases w.1 with a|b
    · exact Or.inl ((T.endpoints _).symm.trans (congrArg (Prod.map T.vertex T.vertex) a))
    · exact Or.inr ((T.endpoints _).symm.trans (congrArg (Prod.map T.vertex T.vertex) b))

/-- Restore the original terminal, edge, and vertex identities in one pass. -/
def route (q : Route T.graph) : Route G where
  src := q.src
  dst := q.dst
  distinct := q.distinct
  steps := q.steps.map (Prod.map T.edge T.vertex)
  walksTo := by rw [←T.terminal,←T.terminal]; exact T.walk _ q.walksTo
  simple := by
    rw [← T.terminal]
    simpa [List.map_map,Function.comp_def] using q.simple.map T.vertex.injective
  interior := by
    intro v mem t eq
    have map : (q.steps.map (Prod.map T.edge T.vertex)).map Prod.snd = (q.steps.map Prod.snd).map T.vertex := by
      simp [List.map_map,Function.comp_def]
    rw [map,←List.map_dropLast] at mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    exact q.interior w hw t (T.vertex.injective (eq.trans (T.terminal t).symm))

theorem uses (q : Route T.graph) (j : Fin T.graph.nE) : (T.route q).uses (T.edge j)=q.uses j := by
  apply Bool.eq_iff_iff.mpr
  simp only [Route.uses,route,List.map_map,List.contains_iff_mem,List.mem_map,Function.comp_def,Prod.map]
  exact exists_congr fun _ => and_congr_right fun _ => T.edge.injective.eq_iff

private theorem unused (q : Route T.graph) (e : Fin G.nE) (dead : c e=0) : (T.route q).uses e=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [Route.uses,route,List.map_map,List.contains_iff_mem,List.mem_map,Function.comp_def,Prod.map] at hit
  obtain ⟨x,_,eq⟩ := hit
  have h := T.pos x.1
  rw [eq,dead] at h
  omega

abbrev stock (F : Stock T.graph) : Stock G := F.map (fun z => (T.route z.1,z.2))

theorem value_eq (F : Stock T.graph) : value (T.stock F)=value F := by
  simp [stock,value,List.map_map,Function.comp_def,route]

theorem feasible {F : Stock T.graph} (ok : Feasible _ T.capacity F) : Feasible G c (T.stock F) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hz
    exact ok.1 _ h
  · intro e
    by_cases pos : 0<c e
    · obtain ⟨j,rfl⟩ := T.cover _ pos
      simpa only [load,stock,List.map_map,Function.comp_def,T.uses] using ok.2 j
    · have z := Nat.eq_zero_of_not_pos pos
      simp [stock,load,List.map_map,Function.comp_def,T.unused _ _ z,z]

/-- Restrict or extend a pin while retaining each physical positive length. -/
def restrictPin (f : Pinned G) : Pinned T.graph :=
  ⟨fun v => f.val (T.vertex v),fun t => by change f.val (T.vertex (T.graph.terminal t))=natural t; rw [T.terminal,f.property]⟩

private noncomputable def liftVertex (x : Fin G.nV) (f : Fin T.graph.nV → Site n m) : Site n m := by
  classical
  exact if p : ∃ v,T.vertex v=x then f p.choose else .center

private theorem liftVertex_eq (v : Fin T.graph.nV) (f : Fin T.graph.nV → Site n m) :
    T.liftVertex (T.vertex v) f=f v := by
  have ex : ∃ x,T.vertex x=T.vertex v := ⟨v,rfl⟩
  simp only [liftVertex,dif_pos ex,T.vertex.injective ex.choose_spec]

noncomputable def extendPin (f : Pinned T.graph) : Pinned G :=
  ⟨fun v => T.liftVertex v f.val,fun t => by change T.liftVertex (G.terminal t) f.val=natural t; rw [←T.terminal,T.liftVertex_eq]; exact f.property t⟩

theorem extend_at (b : Pinned T.graph) (v : Fin T.graph.nV) : (T.extendPin b).val (T.vertex v)=b.val v := T.liftVertex_eq v _

theorem cost_of_pins (a : Pinned G) (b : Pinned T.graph) (eq : ∀ j, a.val (T.vertex j)=b.val j) :
    pinnedCost T.capacity b=pinnedCost c a := by
  let fee (e : Fin G.nE) := lengthOf (G:=G) a.val e*(c e : ℝ)
  apply (Finset.sum_congr rfl (g:=fun j => fee (T.edge j)) ?_).trans (T.sum_live fee (by intro e h; simp [fee,h]))
  intro j _
  change lengthOf (G:=T.graph) b.val j*_ = lengthOf (G:=G) a.val (T.edge j)*_
  rw [lengthOf,lengthOf,←T.endpoints]
  simp only [Prod.map,eq,capacity]

theorem restrict_cost (a : Pinned G) : pinnedCost T.capacity (T.restrictPin a)=pinnedCost c a :=
  T.cost_of_pins a _ (fun _ => rfl)

theorem extend_cost (b : Pinned T.graph) : pinnedCost c (T.extendPin b)=pinnedCost T.capacity b :=
  (T.cost_of_pins _ b (fun j => T.liftVertex_eq j _)).symm

theorem optimal (hn : 0<n) (hm : 0<m) {F : Stock T.graph} (ok : Optimal _ T.capacity F) :
    Optimal G c (T.stock F) := by
  obtain ⟨K,p,nn,cap,tight⟩ := pinned_minmax T.graph hn hm (fun e => (T.capacity e : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value K=pinnedCost T.capacity p at tight
  refine ⟨T.feasible ok.1,fun J hj => ?_⟩
  have h := weakDuality (pinned_admissible (T.extendPin p).val (T.extendPin p).property) hj
  change value J≤pinnedCost c (T.extendPin p) at h
  rw [T.extend_cost,←tight] at h
  exact (h.trans (ok.2 _ ⟨nn,cap⟩)).trans_eq (T.value_eq F).symm

/-- Expand a verified compact path list to its original physical edge IDs. -/
def recover (hn : 0<n) (hm : 0<m) (ans : {ps : Counts T.graph // Optimal _ T.capacity (interpret k ps)}) :
    {ps : Counts G // Optimal G c (interpret k ps)} :=
  ⟨ans.val.map (fun z => (T.route z.1,z.2)),by
    simpa only [interpret,stock,List.map_map,Function.comp_def] using T.optimal hn hm ans.property⟩

end View
end Multiflow.DoubleClique.Island.LiveCore
