import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSiteQuery
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIncidentCatalog

/-! An edge probe maximizes its edge length among the original minimizing
labels. This determines the cut mask and the active port name, even if
different price solvers select different minimizing labels. Build the
physical catalog from the rounded labels themselves. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenCatalog

open EdgePriceQuery OptimizedPricing CutParity CutParity.Restriction CutParity.Recovery PortGeometry
open Frozen Frozen.PortPrices Frozen.IncidentSites Frozen.PhysicalBlock
open AlgorithmArithmeticSparse (Work)
open private equality_at color color_eq nearest nearest_of center_cross midpoint_cross from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortPrices
open private center_label_at center_not_cross center_cost from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryFees
open private bank_mem boundary off off_eq readHit from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIncidentSites
open private pass kept ordinaryVertices pass_cells label fiber from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
open private fromTables fromTables_eq filter_eq edgeTable from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPinIndex
open PositiveSweep FrozenComponentIndex
variable {n m : ℕ} {G : Network n m}

private theorem pinFacts (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (live : 0<c e) {f : Pinned G} (best : f ∈ minimizers G (probe c e)) :
    f ∈ minimizers G c ∧ (0 < edgeLength f e ↔ 0 < cutLength c e) := by
  let ex := BoundedQuery.exact_value (G:=G) hn hm
  obtain ⟨opt,read,_⟩ := readPrice_correct _ ex c e live best
  exact ⟨opt,read ▸ readPrice_positive_iff _ ex c e live⟩

private theorem bankOfCrossing {c : Fin G.nE → Nat} {b e u v s t} {f : Pinned G}
    (S : Finset (Fin G.nV)) (fallback : Terminal n m) (bit : Bool)
    (cross : Crossing c b e u v s t) (joins : G.Joins e u v) (inside : u∈S) (outside : v∉S)
    (armColor : actualColor G v bit=b) (best : f ∈ minimizers G c) (pos : 0 < edgeLength f e) (center : f.val u=.center) :
    centerBank f S fallback e bit=t := by
  have down := equality_at t joins.symm cross.down _ best
  rw [center,center_cost] at down
  unfold centerBank
  simp only [gates_of_crossing S joins inside outside,color_eq,armColor]
  exact nearest_of fallback b cross.destinationColor (by omega)

private theorem centerBank_eq (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) {base}
    (arm : Arm B.G (zeroComponent B.G B.c base)) (fallback : Terminal n m)
    (center : ∀ f ∈ minimizers B.G B.c, f.val base=.center)
    (f : Pinned B.G) (optimal : f ∈ minimizers B.G (probe B.c arm.edge)) :
    centerBank f (zeroComponent B.G B.c base) fallback arm.edge arm.bit =
      centerLabel B.c (zeroComponent B.G B.c base) fallback arm.edge arm.bit := by
  let dual := pinned_minmax B.G hn hm
  rcases portWitness B dual arm with ⟨s,t,cross⟩|⟨a,d,pure,_⟩
  · obtain ⟨best,pos⟩ := pinFacts hn hm B.c arm.edge (by rw [B.one];decide) optimal
    have pos := pos.mpr cross.priced
    have eq := center_label_at B.c _ fallback arm.joins arm.gate.property arm.exterior arm.blue
      arm.bit rfl (center_port_decode center arm.gate.property cross)
    rw [eq]
    unfold centerBank
    simp only [gates_of_crossing _ arm.joins arm.gate.property arm.exterior,color_eq]
    exact nearest_of fallback arm.blue cross.destinationColor
      (center_cross cross arm.joins center arm.gate.property _ best pos)
  · exact (center_not_cross B.c dual center pure).elim

/-- The owner comparison uses a single pin for the named edge, including
a private owner arm of a pure midpoint. -/
private theorem midpointBank_eq (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) {base}
    (arm : Arm B.G (zeroComponent B.G B.c base)) (a : Fin n) (d : Fin m)
    (realized : ∃ f∈minimizers B.G B.c, f.val base=.midpoint a d)
    (f : Pinned B.G) (optimal : f ∈ minimizers B.G (probe B.c arm.edge)) :
    midpointBank f (zeroComponent B.G B.c base) a d arm.edge arm.bit =
      pooledLabel B.c (zeroComponent B.G B.c base) a d arm.edge arm.bit := by
  let dual := pinned_minmax B.G hn hm
  have priced := boundary_positive B.c dual arm.joins arm.gate.property arm.exterior
    (fun g hg => B.core g hg _ (zeroComponent_ordinary B.G B.c arm.gate.property))
  obtain ⟨best,pos⟩ := pinFacts hn hm B.c arm.edge (by rw [B.one];decide) optimal
  have pos := pos.mpr priced
  obtain ⟨g,hg,mid⟩ := realized
  rw [pooled_label_at B.c _ a d arm.joins arm.gate.property arm.exterior arm.blue arm.bit rfl]
  unfold midpointBank
  simp only [gates_of_crossing _ arm.joins arm.gate.property arm.exterior,color_eq]
  apply congrArg (bankTerminal arm.blue)
  congr 1
  apply propext
  rcases portWitness B dual arm with ⟨s,t,cross⟩|⟨i,j,pure,ends⟩
  · exact midpoint_cross a d cross arm.joins ⟨g,hg,
      (zeroComponent_constant B.G B.c arm.gate.property g hg).symm.trans mid⟩ _ best pos
  · obtain ⟨rfl,rfl⟩ := Site.midpoint.inj (mid.symm.trans (pure g hg))
    have atGate := fun z hz => (zeroComponent_constant B.G B.c arm.gate.property z hz).symm.trans (pure z hz)
    have col : terminalBlue (owner arm.blue a d)=arm.blue := by cases arm.blue <;> rfl
    have good := (pure_terminal_bank B.c dual arm.blue a d atGate (owner arm.blue a d) col).mpr rfl
    change (siteDist (natural (owner arm.blue a d)) (f.val arm.outside) <
        siteDist (natural (owner arm.blue a d)) (f.val arm.gate)) ↔ _
    rw [ends, f.property, atGate f best]
    apply iff_of_true _ good
    cases arm.blue <;> simp [owner,siteDist,natural,leftPrice,rightPrice]

private theorem covered (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (nonempty : B.cut≠[]) (x : Fin B.G.nV) (ord : Ordinary B.G x)
    (S : Finset (Fin B.G.nV)) (eqS : S=zeroComponent B.G B.c x) (pins : Fin B.G.nE→Pinned B.G)
    (source : ∀ e, pins e ∈ minimizers B.G (probe B.c e)) (fallback : Terminal n m)
    (atCenter : ∀ e∈PortBudget.edges B.G S,(pins e).val x=.center) :
    ∀ f∈minimizers B.G B.c, ∀ a b,f.val x=.midpoint a b →
      a∈candidates hn S pins fallback (PortBudget.edges B.G S) := by
  subst S
  let S := zeroComponent B.G B.c x
  have ordinary (t) : B.G.terminal t∉S := fun h => zeroComponent_ordinary B.G B.c h t rfl
  obtain ⟨F,opt,r,w,mem,pos,same,redPath,v,hv⟩ := redVisit B hn hm conn nonempty x ord ordinary
  let dual := pinned_minmax B.G hn hm
  have core (u) (ou : Ordinary B.G u) := fun g hg => B.core g hg u ou
  obtain ⟨l,h⟩ := visit_crossings B.c dual opt mem pos same S ordinary v hv
    (boundary_positive B.c dual v.entered.symm v.a.property v.src_out (core _ (zeroComponent_ordinary _ _ v.a.property)))
    (boundary_positive B.c dual v.left v.b.property v.dst_out (core _ (zeroComponent_ordinary _ _ v.b.property)))
  let bit := assignment (pricedSleeve B.c) (fun p => !terminalBlue p.src) false r
  obtain ⟨cl,cr⟩ := visit_colors B.c dual x ordinary core r same v hv false
  have add {u t s z e b} (cross : Crossing B.c b e u z s t) (adj : B.G.Joins e u z)
      (hu : u∈S) (hz : z∉S) (col : actualColor B.G z (bit e)=b) {a : Fin n} (eq : t=.inl a) :
      a∈candidates hn S pins fallback (PortBudget.edges B.G S) := by
    have he := boundary adj hu hz
    obtain ⟨best,priced⟩ := pinFacts hn hm B.c e (by rw [B.one];decide) (source e)
    have pinCenter : (pins e).val u=.center :=
      (zeroComponent_constant B.G B.c hu _ best).symm.trans (atCenter e he)
    apply bank_mem hn S pins fallback he (bit e)
    rw [bankOfCrossing S fallback _ cross adj hu hz col best (priced.mpr cross.priced) pinCenter,eq]
  intro f mf a b mid
  have owns := l.midpoint_owner f mf ((zeroComponent_constant B.G B.c v.a.property f mf).symm.trans mid)
  rw [redPath] at owns
  change Sum.inl a=r.dst ∨ Sum.inl a=r.src at owns
  rcases owns with dst|src
  · exact add h v.left v.b.property v.dst_out cr dst.symm
  · exact add l v.entered.symm v.a.property v.src_out cl src.symm


private def measured (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (nonempty : B.cut≠[]) (U : Component B.G B.c) (pins : Fin B.G.nE→Pinned B.G)
    (source : ∀ e, pins e ∈ minimizers B.G (probe B.c e)) (fallback : Terminal n m)
    (fee : RoundedSiteQuery.Fee n m := fun _ _ => 0) :
    Work (FrozenSiteQuery.Result B.c U.minVertex) := by
  let es := PortBudget.edges B.G U.val
  let x := U.minVertex
  let core := fun f hf => B.core f hf x U.minVertex_spec.1
  match h : es.find? (fun e => off ((pins e).val x)) with
  | some e =>
    have min : pins e∈minimizers B.G B.c := (pinFacts hn hm B.c e (by rw [B.one];decide) (source e)).1
    have hit := List.find?_some (p:=fun e => off ((pins e).val x)) h
    exact ⟨readHit x (pins e) min (core _ min) ((off_eq _).mp hit),0⟩
  | none =>
    have center e (he : e∈es) : (pins e).val x=.center :=
      Classical.byContradiction (fun bad => List.find?_eq_none.mp h e he ((off_eq _).mpr bad))
    exact RoundedSiteQuery.among hn hm B.c x (candidates hn U.val pins fallback es)
      (covered B hn hm conn nonempty x U.minVertex_spec.1 U.val U.minVertex_spec.2.symm pins source fallback center) core fee

private def pinIndex (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m)
    (pins : Fin B.G.nE→Pinned B.G) (src : ∀ e,pins e ∈ minimizers B.G (probe B.c e)) : PinIndex.Result B := by
  let vs := Vector.ofFn (fun v : Fin B.G.nV => decide (∀t,v≠B.G.terminal t))
  let vOrd (v : Fin B.G.nV) := vs[v.val]
  have vo (v) : vOrd v=true ↔ Ordinary B.G v := by simp [vOrd,vs,Ordinary]
  let slots := edgeTable B.G vOrd pins
  let ordinary (e : Fin B.G.nE) := slots[e.val].1
  let paid (e : Fin B.G.nE) := slots[e.val].2
  have oe (e) : ordinary e=true ↔ IsOrdinaryEdge B.G e := by
    simp only [ordinary,slots,edgeTable,Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,vo,IsOrdinaryEdge,Ordinary]
  have paid_eq (e) : paid e=true ↔ e∈B.cut := by
    have unit : 0<B.c e := by rw [B.one];decide
    have p := (pinFacts hn hm B.c e unit (src e)).2
    rw [B.frozen.1]
    simp only [paid,slots,edgeTable,Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,vo,decide_eq_true_eq,p,unit,true_and,IsOrdinaryEdge,Ordinary]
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

private def blockAt (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (fallback : Terminal n m)
    (pins : Fin B.G.nE → Pinned B.G) (source : ∀ e,pins e ∈ minimizers B.G (probe B.c e))
    (U : Component B.G B.c) (selection : FrozenSiteQuery.Result B.c U.minVertex) : PhysicalBlock B U fallback :=
  match selection with
  | .center h => ⟨n,m,.center h,fun e => PortPrices.directCenter (pins e) U.val fallback e,
      fun arm => by simp only [PortPrices.directCenter_eq]; rw [←U.minVertex_spec.2];exact centerBank_eq B hn hm arm fallback h _ (source _)⟩
  | .midpoint a d h => ⟨2,2,.midpoint a d h,fun e => PortPrices.midpointBank (pins e) U.val a d e,
      fun arm => by rw [←U.minVertex_spec.2];exact midpointBank_eq B hn hm arm a d h _ (source _)⟩


private def fromPins (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m)
    (conn : Connected B) (live : B.cut≠[]) (fallback : Terminal n m)
    (pins : Fin B.G.nE→Pinned B.G) (source : ∀ e,pins e ∈ minimizers B.G (probe B.c e))
    (edgeOps : ℕ) (fee : RoundedSiteQuery.Fee n m) : Catalog B fallback :=
  let shared := pinIndex B hn hm pins source
  let I := shared.index
  let blocks := Vector.ofFn (fun i : Fin I.ids.length =>
    let U := I.equiv i
    let selection := measured B hn hm conn live U pins source fallback fee
    let P := blockAt B hn hm fallback pins source U selection.value
    ((⟨U,P⟩ : (W : Component B.G B.c) × PhysicalBlock B W fallback),selection.ops))
  ⟨I,blocks.map Prod.fst,fun i => by simp [blocks],edgeOps,
    ∑ i : Fin I.ids.length, blocks[i.val].2,shared.mask,shared.index_eq,shared.mask_eq,shared.ops,shared.bound⟩

/-- Each edge probe is evaluated once. Each island tests at most two red
candidates per incident boundary edge using the supplied anchored scan. -/
def prepare (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m)
    (conn : Connected B) (live : B.cut≠[]) (fallback : Terminal n m)
    (fee : RoundedSiteQuery.Fee n m := fun _ _ => 0) : Catalog B fallback :=
  let prices := Vector.ofFn (fun e : Fin B.G.nE => RoundedSiteQuery.labels (G:=B.G) hn hm (probe B.c e) fee)
  let pins (e : Fin B.G.nE) := prices[e.val].value
  have source (e) : pins e ∈ minimizers B.G (probe B.c e) := by
    simpa only [pins,prices,Vector.getElem_ofFn,Fin.eta] using RoundedPositiveCalls.labels_minimize (G:=B.G) hn hm (probe B.c e)
  fromPins B hn hm conn live fallback pins source (∑ i : Fin B.G.nE, prices[i.val].ops) fee

end Multiflow.DoubleClique.Island.RoundedFrozenCatalog
