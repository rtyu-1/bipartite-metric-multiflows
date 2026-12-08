import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSearch
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse
import Mathlib.Data.Nat.Log

/-! Test all ordinary single-edge deletions by sharing component labels
between siblings of a balanced subdivision. Each deleted edge is tested
against labels built from precisely the other ordinary edges. -/
namespace Multiflow.DoubleClique.Island.BridgeBatchSearch

open AlgorithmArithmeticSparse
variable {n m : ℕ} {G : Network n m}
private abbrev Edges (G : Network n m) := List (Fin G.nE)

structure Cut (G : Network n m) where
  edge : Fin G.nE
  side : Fin G.nV → Bool
  ordinary : IsOrdinaryEdge G edge
  separates : side (G.edge edge).1 ≠ side (G.edge edge).2
  closed : ∀ j,j≠edge → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2

private structure Labels (G : Network n m) (done : Edges G) where
  cells : Vector (Fin G.nV) G.nV
  links : ∀ e∈done,cells[(G.edge e).1.val]=cells[(G.edge e).2.val]
  preserves : ∀ f : Fin G.nV → Bool,(∀ e∈done,f (G.edge e).1=f (G.edge e).2) → ∀ x : Fin G.nV,f cells[x.val]=f x

private def start (G : Network n m) : Labels G [] :=
  ⟨Vector.ofFn id,by simp,by simp⟩

private def insert {done : Edges G} (L : Labels G done) (e : Fin G.nE) : Labels G (e::done) := by
  let a := L.cells[(G.edge e).1.val]
  let b := L.cells[(G.edge e).2.val]
  let tab := Vector.ofFn (fun x : Fin G.nV => if L.cells[x.val]=b then a else L.cells[x.val])
  refine ⟨tab,?_,?_⟩
  · intro j mem
    rcases List.mem_cons.mp mem with rfl|old
    · simp [tab,a,b]
    · simp only [tab,Vector.getElem_ofFn,L.links _ old]
  · intro f same x
    have old := L.preserves f (fun j hj => same j (List.mem_cons_of_mem _ hj))
    simp only [tab,Vector.getElem_ofFn]
    split
    · rename_i eq
      exact (old _).trans ((same e (by simp)).trans ((old _).symm.trans (congrArg f eq.symm)))
        |>.trans (old x)
    · exact old x

private def extend {done : Edges G} (L : Labels G done) : (more : Edges G) → Labels G (more++done)
  | [] => L
  | e::es => insert (extend L es) e

private abbrev all (G : Network n m) := PositiveSweep.ordinaryEdges G

private theorem distinct (G : Network n m) : (all G).Nodup :=
  (List.nodup_finRange _).filter _

private def single {done : Edges G} (e : Fin G.nE) (L : Labels G done) (order : (e::done).Perm (all G)) :
    {r : Option (Cut G) // r=none → ¬OrdinaryBridge G e} := by
  have nd := order.nodup_iff.mpr (distinct G)
  have missing := (List.nodup_cons.mp nd).1
  have ordinary := (PositiveSweep.mem_ordinaryEdges e).mp (order.mem_iff.mp (by simp))
  have kept (j : Fin G.nE) (ne : j≠e) (ord : IsOrdinaryEdge G j) : j∈done := by
    have h := order.mem_iff.mpr ((PositiveSweep.mem_ordinaryEdges j).mpr ord)
    exact (List.mem_cons.mp h).resolve_left ne
  let a := L.cells[(G.edge e).1.val]
  let b := L.cells[(G.edge e).2.val]
  if eq : a=b then
    refine ⟨none,fun _ ⟨_,side,sep,closed⟩ => sep ?_⟩
    have same (j : Fin G.nE) (hj : j∈done) : side (G.edge j).1=side (G.edge j).2 :=
      closed j (fun eq => missing (eq ▸ hj)) ((PositiveSweep.mem_ordinaryEdges j).mp (order.mem_iff.mp (List.mem_cons_of_mem _ hj)))
    exact (L.preserves side same _).symm.trans ((congrArg side eq).trans (L.preserves side same _))
  else
    let side (x : Fin G.nV) := L.cells[x.val] == a
    refine ⟨some ⟨e,side,ordinary,?_,?_⟩,by simp⟩
    · simpa [side,a,b] using Ne.symm eq
    · intro j ne ord
      simp only [side,L.links j (kept j ne ord)]

private structure Report (G : Network n m) (xs : Edges G) where
  hit : Option (Cut G)
  absent : hit=none → ∀ j∈xs,¬OrdinaryBridge G j
  ops : ℕ

private def browse (depth : Nat) (xs done : Edges G) (L : Labels G done)
    (order : (xs++done).Perm (all G)) (fit : xs.length≤2^depth) :
    {r : Report G xs // r.ops≤(depth+1)*xs.length*(16*(G.nV+1))} := by
  match xs with
  | [] => exact ⟨⟨none,by simp,0⟩,by simp⟩
  | [e] =>
    let t := single e L order
    exact ⟨⟨t.val,by simpa only [List.mem_singleton,forall_eq] using t.property,1⟩,by simp; nlinarith only [Nat.zero_le depth,Nat.zero_le G.nV,Nat.zero_le (depth*G.nV)]⟩
  | i::j::tail =>
    cases depth with
    | zero => simp at fit
    | succ d =>
      let xs := i::j::tail
      let A := xs.take (xs.length/2)
      let B := xs.drop (xs.length/2)
      have both : A++B=xs := List.take_append_drop .. 
      have ab : (A++(B++done)).Perm (all G) := by rw [←List.append_assoc,both]; exact order
      have ba : (B++(A++done)).Perm (all G) := by
        rw [←List.append_assoc]
        exact ((List.perm_append_comm : (B++A).Perm (A++B)).append_right done).trans (by simpa only [List.append_assoc] using ab)
      have lenA : A.length=xs.length/2 := by simp [A,Nat.min_eq_left (Nat.div_le_self ..)]
      have lenB : B.length=xs.length-xs.length/2 := by simp [B]
      have lim : xs.length≤2^d*2 := by simpa only [pow_succ] using fit
      let left := browse d A (B++done) (extend L B) ab (by rw [lenA];omega)
      let right := browse d B (A++done) (extend L A) ba (by rw [lenB];omega)
      let hit := left.val.hit.or right.val.hit
      let paid := left.val.ops+right.val.ops+xs.length*(16*(G.nV+1))
      refine ⟨⟨hit,?_,paid⟩,?_⟩
      · intro no e mem
        have h : left.val.hit=none ∧ right.val.hit=none := by
          cases a : left.val.hit <;> cases b : right.val.hit <;> simp_all [hit,Option.or]
        change e∈xs at mem
        rw [←both,List.mem_append] at mem
        exact mem.elim (left.val.absent h.1 e) (right.val.absent h.2 e)
      · have bound := Nat.add_le_add left.property right.property
        rw [←Nat.add_mul,←Nat.mul_add,←List.length_append,both] at bound
        change _ ≤ (d+1+1)*xs.length*(16*(G.nV+1))
        exact (Nat.add_le_add_right bound _).trans_eq (by ring)
termination_by depth

structure Result (G : Network n m) where
  hit : Option (Cut G)
  miss : hit=none → BridgeSearch.scan G=none
  ops : ℕ

def run (G : Network n m) : Result G := by
  let candidates := all G
  let depth := Nat.clog 2 candidates.length
  let result := (browse depth candidates [] (start G) (by simp [candidates]) (Nat.le_pow_clog (by decide) _)).val
  refine ⟨result.hit,fun none => (BridgeSearch.miss_iff G).mpr ?_,
    12*(n+m+1)*(G.nE+1)+G.nV+result.ops⟩
  rintro ⟨e,bridge⟩
  exact result.absent none e ((PositiveSweep.mem_ordinaryEdges e).mpr bridge.1) bridge

theorem run_ops (G : Network n m) :
    (run G).ops ≤ 12*(n+m+1)*(G.nE+1)+G.nV+(Nat.clog 2 G.nE+1)*G.nE*(16*(G.nV+1)) := by
  let xs := all G
  have len : xs.length≤G.nE := by
    unfold xs all PositiveSweep.ordinaryEdges
    exact (List.length_filter_le ..).trans List.length_finRange.le
  let r := browse (Nat.clog 2 xs.length) xs [] (start G) (by simp [xs]) (Nat.le_pow_clog (by decide) _)
  exact Nat.add_le_add_left (r.property.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.clog_mono_right 2 len) 1) len))) _

end Multiflow.DoubleClique.Island.BridgeBatchSearch
