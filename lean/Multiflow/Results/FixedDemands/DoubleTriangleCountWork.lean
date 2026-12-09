import Multiflow.Optimization.Pricing.AlgorithmArithmeticRepack

/-! Tabulate the directed support of prescribed paths on physical edges.
A visited step compares its physical edge index. A matching index also
reads its endpoint and compares the arriving vertex and direction.
Rows are weighted without expanding their multiplicities. -/
namespace Multiflow.DoubleTriangleCountWork

open AlgorithmFlow AlgorithmArithmetic.Repack
open private orient from Multiflow.Optimization.Pricing.AlgorithmArithmeticRepack

variable {G : Instance}
private abbrev Step (G : Instance) := Fin G.nE × Fin G.nV

private def scan (a : Arc G) : List (Step G) → Bool × ℕ
  | [] => (false,0)
  | (e,v)::xs =>
    if e=a.1 then
      if decide ((G.edge e).1=v)=a.2 then (true,4)
      else
        let tail := scan a xs
        (tail.1,4+tail.2)
    else
      let tail := scan a xs
      (tail.1,1+tail.2)

private theorem scan_spec (a : Arc G) (xs : List (Step G)) :
    ((scan a xs).1=true ↔ a∈xs.map (orient G)) ∧ (scan a xs).2≤4*xs.length := by
  rcases a with ⟨i,d⟩
  induction xs with
  | nil => simp [scan]
  | cons row xs ih =>
    rcases row with ⟨e,v⟩
    by_cases edge : e=i
    · subst e
      by_cases dir : decide ((G.edge i).1=v)=d
      · simp [scan,orient,dir,Prod.mk.injEq,Nat.mul_succ]
      · simp only [scan,if_pos,dir,if_false,List.map_cons,List.mem_cons,orient,
          Prod.mk.injEq,true_and,List.length_cons,Nat.mul_succ]
        exact ⟨by simpa only [Ne.symm dir,false_or] using ih.1,by omega⟩
    · simp only [scan,edge,if_false,List.map_cons,List.mem_cons,orient,Prod.mk.injEq,
        Ne.symm edge,false_and,false_or,List.length_cons,Nat.mul_succ]
      exact ⟨ih.1,by omega⟩

private def query (j : Commodity) (a : Arc G) : NatStock G → ℕ × ℕ
  | [] => (0,0)
  | (p,z)::xs =>
    let tail := query j a xs
    if p.commodity=j then
      let hit := scan a p.steps
      if hit.1 then (z+tail.1,2+hit.2+tail.2) else (tail.1,1+hit.2+tail.2)
    else (tail.1,1+tail.2)

private theorem query_spec (j : Commodity) (a : Arc G) (xs : NatStock G) :
    (query j a xs).1=count xs j a ∧ (query j a xs).2≤(4*G.nE+2)*xs.length := by
  induction xs with
  | nil => simp [query,count]
  | cons row xs ih =>
    rcases row with ⟨p,z⟩
    have tailBound := ih.2
    obtain ⟨membership,scanBound⟩ := scan_spec a p.steps
    change ((scan a p.steps).1=true ↔ a∈routeArcs p) at membership
    have len : p.steps.length≤G.nE := by
      simpa only [routeArcs,List.length_map] using routeArcs_length p
    by_cases label : p.commodity=j
    · cases hit : (scan a p.steps).1 with
      | true =>
        have yes := membership.mp hit
        simp only [query,count,label,if_true,hit,yes,ih.1,List.length_cons,Nat.mul_succ]
        exact ⟨trivial, by omega⟩
      | false =>
        have no : a∉routeArcs p := fun h => by simpa [hit] using membership.mpr h
        simp only [query,count,label,if_true,hit,Bool.false_eq_true,if_false,no,zero_add,ih.1,
          List.length_cons,Nat.mul_succ]
        exact ⟨trivial, by omega⟩
    · simp only [query,count,label,if_false,zero_add,ih.1,List.length_cons,Nat.mul_succ]
      exact ⟨trivial, by omega⟩

private def slot : Commodity → Fin 6
  | ⟨false,.p01⟩ => 0 | ⟨false,.p02⟩ => 1 | ⟨false,.p12⟩ => 2
  | ⟨true,.p01⟩ => 3 | ⟨true,.p02⟩ => 4 | ⟨true,.p12⟩ => 5

private def atSlot (i : Fin 6) : Commodity := Commodity.all[i.val]'i.isLt

private theorem at_slot (j : Commodity) : atSlot (slot j)=j := by
  rcases j with ⟨s,j⟩
  cases s <;> cases j <;> rfl

private def cell (P : NatStock G) (j : Commodity) (e : Fin G.nE) : (ℕ × ℕ) × ℕ :=
  let f := query j (e,false) P
  let t := query j (e,true) P
  ((f.1,t.1),f.2+t.2+4)

/-- A cell holds both directional numerators and the work that produced
them. The stored total includes cell writes, indexed meter reads and sums.
There are two fixed outer-row operations per commodity. -/
structure Table (G : Instance) where
  entries : Vector (Vector ((ℕ × ℕ) × ℕ) G.nE) 6
  ops : ℕ

def Table.get (T : Table G) (j : Commodity) (a : Arc G) : ℕ :=
  let c := T.entries[slot j][a.1]
  if a.2 then c.1.2 else c.1.1

def table (P : NatStock G) : Table G :=
  let entries := Vector.ofFn fun i : Fin 6 =>
    Vector.ofFn fun e : Fin G.nE => cell P (atSlot i) e
  let rows := List.ofFn fun i : Fin 6 =>
    ((List.ofFn fun e : Fin G.nE => entries[i][e].2).sum+2)
  ⟨entries,rows.sum⟩

theorem table_lookup (P : NatStock G) (j : Commodity) (a : Arc G) :
    (table P).get j a=count P j a := by
  rcases a with ⟨e,d⟩
  cases d <;> simp [Table.get,table,at_slot,cell,(query_spec ..).1]

private theorem sum_bound {n B : ℕ} (f : Fin n → ℕ) (h : ∀i,f i≤B) :
    (List.ofFn f).sum≤n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul]
    have tail := ih (fun i => f i.succ) (fun i => h i.succ)
    have head := h 0
    omega

theorem table_bound (P : NatStock G) :
    (table P).ops ≤ 6*(G.nE*(2*((4*G.nE+2)*P.length)+4)+2) := by
  let C := (4*G.nE+2)*P.length
  have cells (i : Fin 6) (e : Fin G.nE) : (cell P (atSlot i) e).2≤2*C+4 := by
    have lo := (query_spec (atSlot i) (e,false) P).2
    have hi := (query_spec (atSlot i) (e,true) P).2
    change (query _ _ _).2+(query _ _ _).2+4≤2*C+4
    dsimp only [C]
    omega
  apply sum_bound
  intro i
  simpa [table] using Nat.add_le_add_right (sum_bound _ (cells i)) 2

end Multiflow.DoubleTriangleCountWork
