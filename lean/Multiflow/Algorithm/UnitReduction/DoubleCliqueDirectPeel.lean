import Multiflow.Existence.InternalEdges.DoubleCliqueDirectTerminalEdges
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase

/-! Remove all physical terminal-to-terminal slots simultaneously. Each
nonloop contributes its full integral capacity on that very edge, and a
terminal loop contributes zero. Every minimizing pin has the same offset. -/
namespace Multiflow.DoubleClique.Island.DirectPeel
open GeneratorAssembly RawPaths OptimizedPricing.SparseNewton.Prepared
open private mem_direct from Multiflow.Existence.InternalEdges.DoubleCliqueDirectTerminalEdges
variable {n m k : ℕ} {G : Network n m}

private structure Cell (c : Fin G.nE→ℕ) (k : ℕ) (e : Fin G.nE) where
  rest : ℕ
  gain : ℕ
  rows : Counts G
  residual : rest=NoSleeves.residual G c e
  charge : ∀ j,loadUnits rows j≤ if j=e then k*(c e-rest) else 0
  score : rewardUnits rows=k*gain
  offset : ∀ f : Pinned G,lengthOf f.val e*c e=lengthOf f.val e*rest+gain
  length : rows.length≤1

private def dropCell (c : Fin G.nE→ℕ) (k : ℕ) (e : Fin G.nE) (direct : e∈NoSleeves.directEdges G)
    (gain0 : ∀ f : Pinned G,lengthOf f.val e*c e=0) : Cell c k e :=
  ⟨0,0,[],by simp [NoSleeves.residual,direct],fun _ => Nat.zero_le _,by simp [rewardUnits],
   fun f => by simpa using gain0 f,by simp⟩

private def keepCell (c : Fin G.nE→ℕ) (k : ℕ) (e : Fin G.nE) (off : e∉NoSleeves.directEdges G) :
    Cell c k e := ⟨c e,0,[],by simp [NoSleeves.residual,off],fun _ => Nat.zero_le _,
      by simp [rewardUnits],fun _ => by simp,by simp⟩

private def cell (c : Fin G.nE→ℕ) (k : ℕ) (roots : Vector (Option (Terminal n m)) G.nV)
    (rootEq : roots=owners G) (e : Fin G.nE) : Cell c k e := by
  let u := (G.edge e).1
  let v := (G.edge e).2
  match hs : roots[u.val],ht : roots[v.val] with
  | some s,some t =>
    have a := (owner_some G u s).mp (rootEq ▸ hs)
    have b := (owner_some G v t).mp (rootEq ▸ ht)
    have ends : G.edge e=(G.terminal s,G.terminal t) := Prod.ext a.symm b.symm
    have direct := (mem_direct G e).mpr ⟨s,t,ends⟩
    if dead : c e=0 then exact dropCell c k e direct (fun _ => by rw [dead,Nat.cast_zero,mul_zero]) else
    if loop : s=t then
      exact dropCell c k e direct (fun f => by simp [lengthOf,ends,f.property,loop,natural_self])
    else
      let p : Route G := ⟨s,t,loop,[(e,G.terminal t)],⟨.inl ends,rfl⟩,
        by simp [G.terminal_injective.ne loop],by simp⟩
      refine ⟨0,dist s t*c e,[(p,k*c e)],by simp [NoSleeves.residual,direct],?_,?_,?_,by simp⟩
      · intro j
        by_cases eq : j=e <;> simp [loadUnits,p,Route.uses,eq,eq_comm]
      · simp [rewardUnits,p,Nat.mul_left_comm]
      · intro f
        simp [lengthOf,ends,f.property,natural_distance]
  | none,_ =>
    exact keepCell c k e (by
      rintro mem
      obtain ⟨s,t,h⟩ := (mem_direct G e).mp mem
      have eq : roots[u.val]=some s := rootEq ▸ (owner_some G _ _).mpr (congrArg Prod.fst h).symm
      simp_all)
  | some _,none =>
    exact keepCell c k e (by
      rintro mem
      obtain ⟨s,t,h⟩ := (mem_direct G e).mp mem
      have eq : roots[v.val]=some t := rootEq ▸ (owner_some G _ _).mpr (congrArg Prod.snd h).symm
      simp_all)

structure Data (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  capacity : Fin G.nE→ℕ
  gain : ℕ
  rows : Counts G
  residual : capacity=NoSleeves.residual G c
  charge : ∀ j,loadUnits rows j≤k*(c j-capacity j)
  score : rewardUnits rows=k*gain
  offset : ∀ f : Pinned G,pinnedCost c f=pinnedCost capacity f+gain
  length : rows.length≤G.nE

/-- One terminal-owner vector and one cell per physical edge, including
distinct records for parallel edges. -/
def prepare (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) :
    Multiflow.AlgorithmArithmeticSparse.Work (Data G c k) := by
  let roots := ownerTable G
  let entry (e : Fin G.nE) : (j : Fin G.nE) × Cell c k j := ⟨e,cell c k roots.value rfl e⟩
  let slots := Vector.ofFn entry
  let x (e : Fin G.nE) : Cell c k e :=
    have h : slots[e.val]=entry e := Vector.getElem_ofFn e.isLt
    have i : slots[e.val].1=e := congrArg Sigma.fst h
    Eq.mp (congrArg (Cell c k) i) (slots[e.val]).2
  let rows (es : List (Fin G.nE)) := es.flatMap (fun e => (x e).rows)
  let es := List.finRange G.nE
  let d (e : Fin G.nE) := (x e).rest
  let g (e : Fin G.nE) := (x e).gain
  let gain := (es.map g).sum
  have cap (xs : List (Fin G.nE)) (j : Fin G.nE) : loadUnits (rows xs) j ≤
      (xs.map fun e => if j=e then k*(c e-d e) else 0).sum := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simpa [rows,loadUnits,List.map_append] using Nat.add_le_add ((x e).charge j) ih
  have score (xs : List (Fin G.nE)) : rewardUnits (rows xs)=k*(xs.map g).sum := by
    induction xs with
    | nil => simp [rows,rewardUnits]
    | cons e xs ih =>
      change rewardUnits ((x e).rows++rows xs)=_
      simp only [rewardUnits,List.map_append,List.sum_append] at ih ⊢
      rw [show ((x e).rows.map (fun z => dist z.1.src z.1.dst*z.2)).sum=k*g e from (x e).score,ih]
      simp [Nat.mul_add]
  have length (xs : List (Fin G.nE)) : (rows xs).length ≤ xs.length := by
    induction xs with
    | nil => rfl
    | cons e xs ih => exact (List.length_append ..) ▸ (by
        have := (x e).length
        change (x e).rows.length+(rows xs).length≤xs.length+1
        omega)
  refine ⟨⟨d,gain,rows es,funext (fun e => (x e).residual),fun j => ?_,score es,fun f => ?_,
    (length es).trans_eq List.length_finRange⟩,roots.ops+20*G.nE+1⟩
  · have h := cap es j
    simp only [es,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at h
    exact h.trans_eq (by simp)
  · have split := Finset.sum_congr (s₁:=Finset.univ) rfl (fun e _ => (x e).offset f)
    simp only [Finset.sum_add_distrib] at split
    have eq : gain=∑ e,g e := by simp [gain,es,←List.sum_toFinset _ (List.nodup_finRange _)]
    change (∑ e,lengthOf f.val e*(c e:ℝ))=(∑ e,lengthOf f.val e*(d e:ℝ))+(gain:ℝ)
    rw [eq,Nat.cast_sum]
    exact split

theorem prepare_ops (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) :
    (prepare G c k).ops≤G.nV*(n+m)+20*G.nE+1 := Nat.add_le_add_right (Nat.add_le_add_right (owner_table_ops G) _) _

end Multiflow.DoubleClique.Island.DirectPeel
