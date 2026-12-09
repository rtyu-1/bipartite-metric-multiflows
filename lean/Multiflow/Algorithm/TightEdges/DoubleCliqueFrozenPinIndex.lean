import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkOptimal
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortPrices

/-! Build the paid-edge mask and the ordinary-component index directly
from the stored edge pins. Constructing this index never reads the cut
list, even when an external mathematical instance contains duplicate IDs. -/
namespace Multiflow.DoubleClique.Island.Frozen.PinIndex
open CutParity PositiveSweep EdgePriceQuery OptimizedPricing FrozenComponentIndex
open private pass kept ordinaryVertices pass_cells label fiber from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
open private roots from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweep
variable {n m : Nat} {G : Network n m}

private def fromTables {c : Fin G.nE→Nat} (table : Vector (Fin G.nV) G.nV) (ids : List (Fin G.nV))
    (spec : ∃ I : Index G c, table=I.table ∧ ids=I.ids) : Index G c where
  table := table
  ids := ids
  distinct := by obtain ⟨I,_,names⟩ := spec;rw [names];exact I.distinct
  covers := by obtain ⟨I,cells,names⟩ := spec;rw [cells,names];exact I.covers
  correct := by obtain ⟨I,cells,_⟩ := spec;rw [cells];exact I.correct

private theorem fromTables_eq {c : Fin G.nE→Nat} (I : Index G c) (table ids cells names) :
    fromTables table ids ⟨I,cells,names⟩=I := by cases cells;cases names;cases I;rfl

private theorem positive (B : Instance n m) (hn : 0<n) (hm : 0<m) (e : Fin B.G.nE) :
    0<edgeLength (PortPrices.pin hn hm B.c e) e ↔ 0<cutLength B.c e := by
  have pos : 0<B.c e := by rw [B.one];decide
  let ex := BoundedQuery.exact_value (G:=B.G) hn hm
  have hit := (readPrice_correct _ ex B.c e pos (BoundedQuery.labels_minimize hn hm (probe B.c e))).2.1
  exact (hit ▸ readPrice_positive_iff _ ex B.c e pos)

structure Result (B : Instance n m) where
  index : Index B.G B.c
  mask : Vector Bool B.G.nE
  index_eq : index=B.componentIndex
  mask_eq : mask=WalkTrace.mask B
  ops : Nat
  bound : ops≤32*(1+B.G.nV+B.G.nE)^2

private theorem filter_eq {α : Type} (xs : List α) (f g : α→Bool) (h : ∀ x∈xs,f x=g x) :
    xs.filter f=xs.filter g := List.filter_congr h

private def edgeTable (G : Network n m) (vOrd : Fin G.nV→Bool) (pins : Fin G.nE→Pinned G) :=
  Vector.ofFn (fun e : Fin G.nE =>
    let ends := G.edge e
    let ord := vOrd ends.1 && vOrd ends.2
    (ord,ord && decide (0<edgeLength (pins e) e)))

def prepare (B : Instance n m) (hn : 0<n) (hm : 0<m)
    (pins : Fin B.G.nE→Pinned B.G) (src : ∀e,pins e=PortPrices.pin hn hm B.c e) : Result B := by
  let vs := Vector.ofFn (fun v : Fin B.G.nV => decide (∀t,v≠B.G.terminal t))
  let vOrd (v : Fin B.G.nV) := vs[v.val]
  have vo (v) : vOrd v=true ↔ Ordinary B.G v := by simp [vOrd,vs,Ordinary]
  let slots := edgeTable B.G vOrd pins
  let ordinary (e : Fin B.G.nE) := slots[e.val].1
  let paid (e : Fin B.G.nE) := slots[e.val].2
  have oe (e) : ordinary e=true ↔ IsOrdinaryEdge B.G e := by
    simp only [ordinary,slots,edgeTable,Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,vo,IsOrdinaryEdge,Ordinary]
  have paid_eq (e) : paid e=true ↔ e∈B.cut := by
    have p := positive B hn hm e
    have unit : 0<B.c e := by rw [B.one];decide
    rw [B.frozen.1]
    simp only [paid,slots,edgeTable,Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,vo,decide_eq_true_eq,src,p,unit,true_and,IsOrdinaryEdge,Ordinary]
  let old := (List.finRange B.G.nE).filter ordinary
  have old_eq : old=ordinaryEdges B.G := by
    apply filter_eq
    intro e _
    apply Bool.eq_iff_iff.mpr
    have h := mem_ordinaryEdges (G:=B.G) e
    simp only [ordinaryEdges,List.mem_filter,List.mem_finRange,true_and] at h
    exact (oe e).trans h.symm
  let es := old.filter fun e => !paid e
  have es_eq : es=kept B.G B.cut := by
    unfold kept
    rw [←old_eq]
    apply filter_eq
    intro e _
    apply Bool.eq_iff_iff.mpr
    simp [←paid_eq e]
  let vertices := (List.finRange B.G.nV).filter vOrd
  have veq : vertices=ordinaryVertices B.G := by
    apply filter_eq;intro v _; simp [vOrd,vs]
  let run := pass B.G es
  let keys := (vertices.map (label run.1)).dedup
  have sameT : run.1=B.componentIndex.table := by dsimp only [run];rw [es_eq];rfl
  have sameI : keys=B.componentIndex.ids := by dsimp only [keys,run];rw [veq,es_eq];rfl
  let I := fromTables run.1 keys ⟨B.componentIndex,sameT,sameI⟩
  let flags := slots.map Prod.snd
  have flags_eq : flags=WalkTrace.mask B := by
    apply Vector.ext
    intro i hi
    change flags[i]=_
    simp only [flags,Vector.getElem_map,WalkTrace.mask,Vector.getElem_ofFn]
    let e : Fin B.G.nE := ⟨i,hi⟩
    change paid e=decide (e∈B.cut)
    apply Bool.eq_iff_iff.mpr
    simp [paid_eq]
  let work := 4*B.G.nV*(1+n+m)+12*B.G.nE+4*run.2+4*B.G.nV*(1+B.G.nV)+1
  refine ⟨I,flags,fromTables_eq B.componentIndex run.1 keys sameT sameI,flags_eq,work,?_⟩
  have relabel : run.2≤(B.G.nE+1)*B.G.nV := by
    have h := (List.length_filter_le (fun e => !paid e) old).trans (List.length_filter_le ordinary (List.finRange _))
    simp only [List.length_finRange] at h
    rw [show run.2=(es.length+1)*B.G.nV from pass_cells ..]
    change es.length≤B.G.nE at h
    exact Nat.mul_le_mul_right _ (by omega)
  have rootsBound : n+m≤B.G.nV := by simpa [Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
  have init := Nat.mul_le_mul_left (4*B.G.nV) (by omega : 1+n+m≤1+B.G.nV)
  dsimp only [work]
  nlinarith only [init,relabel]

end Multiflow.DoubleClique.Island.Frozen.PinIndex
