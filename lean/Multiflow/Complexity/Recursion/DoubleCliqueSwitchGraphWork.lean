import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Materialize the physical switch and padding tables. Use one array of
turns, one contact list shared by every port, one last crossing per wire,
and one endpoint/degree table for all padding slots. -/
namespace Multiflow.DoubleClique.StockLanes.SwitchFrame
open SparseTurns SparseTurns.SwitchGraph GeneratorAssembly AlgorithmArithmeticSparse FourValent
open private number contacts wire base entrance segments lastPort sitePorts pairs closeSite internalEdges terminal
  from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
variable {n m : ℕ} (G : Network n m) (rows : List (Row G))
private abbrev H := network G rows
private abbrev P := Pad.graph (H G rows)

structure Prepared where
  switchSize : ℕ
  switchSize_eq : switchSize=(H G rows).nE
  endpoints : Vector (Fin (P G rows).nV × Fin (P G rows).nV) (P G rows).nE
  edge_eq : ∀ i : Fin (P G rows).nE, endpoints[i.val]=(P G rows).edge i
  capacities : Vector ℕ (P G rows).nE
  capacity_eq : ∀ i : Fin (P G rows).nE, capacities[i.val]=Pad.cap (H G rows) i

/-- Preserve every old physical vertex, edge, and padding ID. -/
def Prepared.graph (a : Prepared G rows) : Network n m :=
  { P G rows with edge := fun f => a.endpoints[f.val] }

theorem Prepared.graph_eq (a : Prepared G rows) : a.graph G rows=P G rows := by
  change { P G rows with edge:=fun f => a.endpoints[f.val] }=P G rows
  dsimp only
  congr 1
  exact funext a.edge_eq

def Prepared.capacity (a : Prepared G rows) (f : Fin (a.graph G rows).nE) := a.capacities[f.val]

def prepare : Work (Prepared G rows) := by
  let U := H G rows
  let R := rows.toArray
  let cs := (List.finRange rows.length).flatMap fun i =>
    [((R[i.val]'(by simp [R])).arrival,i),((R[i.val]'(by simp [R])).departure,i)]
  have csEq : cs=contacts G rows := rfl
  let wires := Vector.ofFn fun p : Port G =>
    (cs.filter (fun z => decide (z.1=p))).map fun z => (.inr z.2 : Vertex G rows)
  have wEq (p : Port G) : wires[p.val]=wire G rows p := (Vector.getElem_ofFn p.isLt).trans (by rw [csEq];rfl)
  let last := Vector.ofFn fun p : Port G => wires[p.val].getLastD (base G rows p)
  have lastEq (p : Port G) : last[p.val]=lastPort G rows p := (Vector.getElem_ofFn p.isLt).trans (by rw [wEq];rfl)
  let clos (v : Fin G.nV) := if terminal G v then [] else pairs ((sitePorts G v).map (fun p => last[p.val]))
  have clEq (v : Fin G.nV) : clos v=closeSite G rows v := by simp only [clos,closeSite,lastEq]
  let seg := (List.finRange (2*G.nE)).flatMap fun p => segments (base G rows p) wires[p.val]
  let closing := (List.finRange G.nV).flatMap clos
  let inside := (seg++closing).toArray
  have ok : inside=(internalEdges G rows).toArray := by simp only [inside,seg,closing,internalEdges,wEq,funext clEq]
  let old := Vector.ofFn fun e : Fin U.nE =>
    let z := if h : e.val<G.nE then
      let i : Fin G.nE := ⟨e.val,h⟩
      (entrance G rows (port G i false),entrance G rows (port G i true))
    else inside[e.val-G.nE]'(by rw [ok,List.size_toArray]; have hi := e.isLt; change _<G.nE+_ at hi;omega)
    (number G rows z.1,number G rows z.2)
  have oldEq (e : Fin U.nE) : old[e.val]=U.edge e := by
    rw [show old[e.val]=_ from Vector.getElem_ofFn e.isLt]
    by_cases h : e.val<G.nE <;> simp only [h,dif_pos,dif_neg,ok,U,H,network,List.getElem_toArray]
    all_goals rfl
  let deg := Vector.ofFn fun v : Fin U.nV => 
    ∑ e : Fin U.nE, ((if old[e.val].1=v then 1 else 0)+(if old[e.val].2=v then 1 else 0))
  have degEq (v : Fin U.nV) : deg[v.val]=degree U (fun _ => 1) v := by
    rw [show deg[v.val]=_ from Vector.getElem_ofFn v.isLt]
    simp only [degree,oldEq]
  let caps := Vector.ofFn fun f : Fin (Pad.graph U).nE => match (Pad.num U).symm f with
    | .inl _ => 1
    | .inr (v,b) => if FourValent.ordinary U v=true ∧ (deg[v.val]=0 ∨ (deg[v.val]=2 ∧ b=false)) then 1 else 0
  let es := Vector.ofFn fun f : Fin (Pad.graph U).nE => match (Pad.num U).symm f with
    | .inl e => old[e.val]
    | .inr (v,_) => (v,v)
  have edgesOk (f : Fin (Pad.graph U).nE) : es[f.val]=(Pad.graph U).edge f := by
    apply (Vector.getElem_ofFn f.isLt).trans
    change (match (Pad.num U).symm f with | .inl e => old[e.val] | .inr (v,_) => (v,v))=_
    simp only [Pad.graph,oldEq]
    cases x : (Pad.num U).symm f with
    | inl => rfl
    | inr z => cases z;rfl
  have capsOk (f : Fin (Pad.graph U).nE) : caps[f.val]=Pad.cap U f := by
    apply (Vector.getElem_ofFn f.isLt).trans
    unfold Pad.cap Pad.loopCap
    cases x : (Pad.num U).symm f with
    | inl e => rfl
    | inr z => cases z;simp only [degEq]
  let report : Prepared G rows := ⟨G.nE+inside.size,(by rw [ok,List.size_toArray];rfl),es,edgesOk,caps,capsOk⟩
  let physicalSize := 1+G.nV+G.nE+rows.length
  exact ⟨report,64*physicalSize^3+(12*(rows.length+1)+16*(2*G.nE+1)*(2*rows.length+1)+
    16*(G.nV+1)*(2*G.nE+n+m+1)+16*((H G rows).nE+1)*(n+m+1)+
    12*((H G rows).nV+1)*((H G rows).nE+1)+12*((P G rows).nE+1)*(n+m+1))⟩

private abbrev Instance (n m : ℕ) := (H : Network n m) × (Fin H.nE→ℕ)

private def applyAt {α : Type*} {F : α → Type*} (f : ∀ x,F x) (x y : α) (eq : x=y) : F y :=
  eq ▸ f x

private theorem applyAt_eq {α : Type*} {F : α → Type*} (f : ∀ x,F x) (x y : α) (eq : x=y) :
    applyAt f x y eq=f y := by cases eq;rfl

private theorem Prepared.instance_eq (a : Prepared G rows) :
    (⟨a.graph G rows,a.capacity G rows⟩ : Instance n m)=⟨P G rows,Pad.cap (H G rows)⟩ :=
  Sigma.ext (a.graph_eq G rows) (heq_of_eq (funext a.capacity_eq))

/-- A solver consumes the cached graph and capacities. The transported
result still has its original physical type, including the padded edge IDs.
All equality transports erase at runtime. -/
def Prepared.run {β : (H : Network n m) → (Fin H.nE→ℕ) → Type*} (a : Prepared G rows)
    (solve : (H : Network n m) → (d : Fin H.nE→ℕ) → β H d) :
    β (P G rows) (Pad.cap (H G rows)) :=
  applyAt (F:=fun p : Instance n m => β p.1 p.2) (fun p => solve p.1 p.2) _ _ (a.instance_eq G rows)

theorem Prepared.run_eq {β : (H : Network n m) → (Fin H.nE→ℕ) → Type*} (a : Prepared G rows)
    (solve : (H : Network n m) → (d : Fin H.nE→ℕ) → β H d) :
    a.run G rows solve=solve (P G rows) (Pad.cap (H G rows)) :=
  applyAt_eq (F:=fun p : Instance n m => β p.1 p.2) (fun p => solve p.1 p.2) _ _ (a.instance_eq G rows)

/-- Bounds hold even for unused physical slots and isolated vertices. -/
theorem prepare_ops {S : ℕ} (fit : 1+G.nV+G.nE+rows.length≤S) :
    (prepare G rows).ops≤64*S^3+1500*S^2 := by
  let T := H G rows
  let P := Pad.graph T
  have V : G.nV+1≤S := by omega
  have E : G.nE+1≤S := by omega
  have R : rows.length+1≤S := by omega
  have roots := OptimizedPricing.SparseNewton.QueryBudget.terminal_count G
  have sizes := physical_size G rows
  have TV : T.nV+1≤4*S := by dsimp only [T,H];omega
  have TE : T.nE+1≤4*S := by dsimp only [T,H];omega
  have PE : P.nE=T.nE+T.nV*2 := by simp [P,Pad.graph,Pad.Edge]
  have pp : P.nE+1≤12*S := by omega
  apply Nat.add_le_add (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left fit 3))
  change 12*(rows.length+1)+16*(2*G.nE+1)*(2*rows.length+1)+16*(G.nV+1)*(2*G.nE+n+m+1)+
    16*(T.nE+1)*(n+m+1)+12*(T.nV+1)*(T.nE+1)+12*(P.nE+1)*(n+m+1)≤_
  have a := Nat.mul_le_mul_left 12 R
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega : 2*G.nE+1≤2*S)) (by omega : 2*rows.length+1≤2*S)
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left 16 V) (by omega : 2*G.nE+n+m+1≤2*S)
  have d := Nat.mul_le_mul (Nat.mul_le_mul_left 16 TE) (by omega : n+m+1≤S)
  have e := Nat.mul_le_mul (Nat.mul_le_mul_left 12 TV) TE
  have f := Nat.mul_le_mul (Nat.mul_le_mul_left 12 pp) (by omega : n+m+1≤S)
  have sq : S≤S*S := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith only [a,b,c,d,e,f,sq]

end Multiflow.DoubleClique.StockLanes.SwitchFrame
