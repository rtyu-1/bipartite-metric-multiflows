import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCore
import Multiflow.Model.TerminalMetrics.DoubleCliquePadding

/-! Reindex the physical support and both terminal parts. Ordered colors and
all edge IDs survive unchanged. Retain every endpoint and an optional seedRoots
of original roots on each side to support local small-arity solver calls. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals
open AlgorithmArithmeticSparse
variable {n m : ℕ} {G : Network n m}

structure View (G : Network n m) where
  red : ℕ
  blue : ℕ
  size : ℕ
  redTag : Fin red ↪ Fin n
  blueTag : Fin blue ↪ Fin m
  vertex : Fin size ↪ Fin G.nV
  endpoints : Fin G.nE → Fin size × Fin size
  edges : ∀ e,Prod.map vertex vertex (endpoints e)=G.edge e
  terminal : Terminal red blue ↪ Fin size
  commute : ∀ t,vertex (terminal t)=G.terminal (Sum.map redTag blueTag t)
  represented : ∀ t v,G.terminal t=vertex v → ∃ s,t=Sum.map redTag blueTag s

def View.graph (T : View G) : Network T.red T.blue := ⟨T.size,G.nE,T.endpoints,T.terminal,T.terminal.injective⟩

private def seedRoots (a k : ℕ) := (List.finRange (min a k)).map (Fin.castLE (Nat.min_le_right a k))

private theorem seedRoots_len (a k : ℕ) : (seedRoots a k).length=min a k := by simp [seedRoots]

private theorem seedRoots_nodup (a k : ℕ) : (seedRoots a k).Nodup :=
  (List.nodup_finRange _).map (fun _ _ eq => Fin.ext (congrArg (fun z : Fin k => z.val) eq))

private def lookup {k : ℕ} (xs : List (Fin k)) (nd : xs.Nodup) : Fin xs.length ↪ Fin k :=
  let entries := xs.toArray.toVector
  ⟨fun i => entries[i.val],fun a b eq => nd.get_inj_iff.mp (by simpa [entries] using eq)⟩

private theorem lookup_eq {k : ℕ} (xs : List (Fin k)) (nd : xs.Nodup) (i : Fin xs.length) :
    lookup xs nd i=xs.get i := by simp [lookup]

private def index {k : ℕ} (xs : List (Fin k)) (nd : xs.Nodup) (v : Fin k) (mem : v∈xs) : Fin xs.length :=
  (nd.getEquiv xs).symm ⟨v,mem⟩

private theorem lookup_index {k : ℕ} (xs : List (Fin k)) (nd : xs.Nodup) (v : Fin k) (mem : v∈xs) :
    lookup xs nd (index xs nd v mem)=v := (lookup_eq _ _ _).trans (congrArg Subtype.val ((nd.getEquiv xs).apply_symm_apply ⟨v,mem⟩))

private def verts (G : Network n m) (padRed padBlue : ℕ) :=
  (((List.finRange G.nE).flatMap (fun e => [(G.edge e).1,(G.edge e).2]))++
    (seedRoots padRed n).map (fun t => G.terminal (.inl t))++
    (seedRoots padBlue m).map (fun t => G.terminal (.inr t))).dedup

private theorem verts_length (G : Network n m) (a b : ℕ) : (verts G a b).length≤2*G.nE+a+b := by
  have len (xs : List (Fin G.nE)) : (xs.flatMap (fun e => [(G.edge e).1,(G.edge e).2])).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons e xs ih => simp [ih,Nat.mul_add,add_comm];omega
  apply (List.Sublist.length_le (List.dedup_sublist _)).trans
  simp [len,seedRoots_len];omega

private def redList (G : Network n m) (vs : List (Fin G.nV)) := (List.finRange n).filter (fun t => G.terminal (.inl t)∈vs)
private def blueList (G : Network n m) (vs : List (Fin G.nV)) := (List.finRange m).filter (fun t => G.terminal (.inr t)∈vs)

/-- Tabulate both injections. The only scans over the original terminal
parts are membership tests against the short list of retained vertices. -/
def prepare (G : Network n m) (a b : ℕ) : Work (View G) := by
  let vs := verts G a b
  let rs := redList G vs
  let bs := blueList G vs
  have vn : vs.Nodup := List.nodup_dedup _
  have rn : rs.Nodup := (List.nodup_finRange n).filter _
  have bn : bs.Nodup := (List.nodup_finRange m).filter _
  let vi := lookup vs vn
  let ri := lookup rs rn
  let bi := lookup bs bn
  have redIn (i) : i∈rs ↔ G.terminal (.inl i)∈vs := by simp [rs,redList]
  have blueIn (i) : i∈bs ↔ G.terminal (.inr i)∈vs := by simp [bs,blueList]
  have meet (e) : (G.edge e).1∈vs ∧ (G.edge e).2∈vs := by
    have mem (v : Fin G.nV) (h : v∈[(G.edge e).1,(G.edge e).2]) :
        v∈(List.finRange G.nE).flatMap (fun i => [(G.edge i).1,(G.edge i).2]) :=
      List.mem_flatMap.mpr ⟨e,List.mem_finRange _,h⟩
    simp only [vs,verts,List.mem_dedup,List.mem_append]
    exact ⟨.inl (.inl (mem _ (by simp))),.inl (.inl (mem _ (by simp)))⟩
  let pair (e) := (index vs vn (G.edge e).1 (meet e).1,index vs vn (G.edge e).2 (meet e).2)
  let ends := Vector.ofFn pair
  let tag := Sum.map ri bi
  have tagged (t : Terminal rs.length bs.length) : G.terminal (tag t)∈vs := by
    cases t with
    | inl i => exact (redIn _).mp (by rw [show ri i=rs.get i from lookup_eq _ _ _];exact rs.get_mem _)
    | inr i => exact (blueIn _).mp (by rw [show bi i=bs.get i from lookup_eq _ _ _];exact bs.get_mem _)
  let roots := Vector.ofFn fun i : Fin (rs.length+bs.length) =>
    index vs vn (G.terminal (tag (finSumFinEquiv.symm i))) (tagged _)
  let root := fun t : Terminal rs.length bs.length => roots[(finSumFinEquiv t).val]
  have agree (t) : vi (root t)=G.terminal (tag t) := by
    simp only [root,roots,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
    exact lookup_index _ _ _ _
  have tagInj : Function.Injective tag := Sum.map_injective.mpr ⟨ri.injective,bi.injective⟩
  let total := 2*G.nE+min a n+min b m
  refine ⟨⟨rs.length,bs.length,vs.length,ri,bi,vi,fun e => ends[e.val],?_,
    ⟨root,fun i j eq => tagInj (G.terminal_injective ((agree i).symm.trans ((congrArg vi eq).trans (agree j))))⟩,agree,?_⟩,
    24*(total+1)^2+8*(n+m)*(total+1)⟩
  · intro e
    change Prod.map vi vi (Vector.ofFn pair)[e.val]=_
    rw [Vector.getElem_ofFn e.isLt]
    exact Prod.ext (lookup_index _ _ _ _) (lookup_index _ _ _ _)
  · intro t v eq
    have mem : G.terminal t∈vs := by rw [eq,show vi v=vs.get v from lookup_eq _ _ _];exact vs.get_mem _
    cases t with
    | inl i => exact ⟨.inl (index rs rn i ((redIn i).mpr mem)),congrArg Sum.inl (lookup_index _ _ _ _).symm⟩
    | inr i => exact ⟨.inr (index bs bn i ((blueIn i).mpr mem)),congrArg Sum.inr (lookup_index _ _ _ _).symm⟩

theorem size_bound (G : Network n m) (a b : ℕ) : (prepare G a b).value.size≤2*G.nE+a+b := verts_length G a b

theorem prepare_ops (G : Network n m) (a b : ℕ) : (prepare G a b).ops≤
    24*(2*G.nE+a+b+1)^2+8*(n+m)*(2*G.nE+a+b+1) := by
  change 24*(2*G.nE+min a n+min b m+1)^2+8*(n+m)*(2*G.nE+min a n+min b m+1)≤_
  gcongr <;> apply Nat.min_le_left

theorem View.arities (T : View G) : T.red≤n ∧ T.blue≤m ∧ T.red+T.blue≤T.size := by
  refine ⟨?_,?_,?_⟩
  · simpa using Fintype.card_le_of_injective _ T.redTag.injective
  · simpa using Fintype.card_le_of_injective _ T.blueTag.injective
  · simpa [Terminal] using Fintype.card_le_of_injective _ T.terminal.injective

theorem part_bounds (G : Network n m) (a b : ℕ) :
    min a n≤(prepare G a b).value.red ∧ min b m≤(prepare G a b).value.blue := by
  let vs := verts G a b
  have r (i : Fin n) (hi : i∈seedRoots a n) : i∈redList G vs := by
    simp [redList,vs,verts];exact .inr (.inl ⟨i,hi,rfl⟩)
  have s (i : Fin m) (hi : i∈seedRoots b m) : i∈blueList G vs := by
    simp [blueList,vs,verts];exact .inr (.inr ⟨i,hi,rfl⟩)
  have left := List.Subperm.length_le ((seedRoots_nodup a n).subperm (fun _ h => r _ h))
  have right := List.Subperm.length_le ((seedRoots_nodup b m).subperm (fun _ h => s _ h))
  exact ⟨(seedRoots_len a n).symm ▸ left,(seedRoots_len b m).symm ▸ right⟩

end Multiflow.DoubleClique.Island.ActiveTerminals
