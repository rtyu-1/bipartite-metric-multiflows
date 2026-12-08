import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBlocks

/-! Index an island's physical copy endpoints and capacities before a local
solver runs. Rank queries use the parent vertex order, keeping the numerical
vertices and edges of the canonical doubled network. -/
namespace Multiflow.DoubleClique.Island.Frozen.LocalNetworkIndex
open CutParity AlgorithmArithmeticSparse
variable {n m p q : Nat} {G : Network n m}

private def locate {v : Nat} (x : Fin v) : List (Fin v) → Work Nat
  | [] => ⟨0,0⟩
  | y::ys => if x=y then ⟨0,1⟩ else
      let r := locate x ys
      ⟨r.value+1,r.ops+1⟩

private theorem locate_eq {v : Nat} (x : Fin v) (xs : List (Fin v)) :
    (locate x xs).value=xs.idxOf x ∧ (locate x xs).ops≤xs.length := by
  induction xs with
  | nil => simp [locate]
  | cons y ys ih =>
    by_cases h : x=y
    · subst y; simp [locate]
    · simp [locate,List.idxOf_cons,h,Ne.symm h,ih.1,ih.2]

private def ordered (G : Network n m) (S : Finset (Fin G.nV)) :=
  (List.finRange G.nV).filter (fun v => decide (v∈S))

private theorem ordered_eq (S : Finset (Fin G.nV)) : ordered G S=S.sort (·≤·) := by
  let xs := ordered G S
  have nd : xs.Nodup := (List.nodup_finRange _).filter _
  have eq : xs.toFinset=S := by ext v;simp [xs,ordered]
  have actual := ((List.toFinset_sort _ nd).mpr ((List.pairwise_le_finRange _).filter _)).symm
  rwa [eq] at actual

private abbrev canonical (S : Finset (Fin G.nV)) (tag : Fin G.nE→Bool→Terminal p q) :=
  localNetwork G S tag

private def inner (S : Finset (Fin G.nV)) (tag : Fin G.nE→Bool→Terminal p q)
    (j : Fin S.card) : Fin (canonical S tag).nV :=
  ⟨j.val,by have := j.isLt;simp [canonical,localNetwork,LocalVertex,Terminal];omega⟩

private def root (S : Finset (Fin G.nV)) (tag : Fin G.nE→Bool→Terminal p q)
    (t : Terminal p q) : Fin (canonical S tag).nV :=
  ⟨S.card+(finSumFinEquiv t).val,by have := (finSumFinEquiv t).isLt;simp [canonical,localNetwork,LocalVertex,Terminal]⟩

private theorem root_eq (S : Finset (Fin G.nV)) (tag : Fin G.nE→Bool→Terminal p q) (t) :
    root S tag t=(canonical S tag).terminal t := by rfl

private def finish (S : Finset (Fin G.nV)) (tag : Fin G.nE→Bool→Terminal p q)
    (rank : Nat) (t : Terminal p q) : Fin (canonical S tag).nV :=
  if h : rank<S.card then inner S tag ⟨rank,h⟩ else root S tag t

private theorem finish_eq (S : Finset (Fin G.nV)) (tag : Fin G.nE→Bool→Terminal p q)
    (v : Fin G.nV) (t : Terminal p q) :
    finish S tag ((ordered G S).idxOf v) t=vertexNumber G S p q (endpoint G S t v) := by
  by_cases mem : v∈S
  · have has : v∈ordered G S := by simp [ordered,mem]
    have bound : (ordered G S).idxOf v<S.card := by simpa [ordered_eq] using List.idxOf_lt_length has
    simp only [finish,dif_pos bound,endpoint,dif_pos mem]
    apply Fin.ext
    simp only [inner,vertexNumber,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left]
    simp [ordered_eq,Finset.orderIsoOfFin_symm_apply]
    congr 2; exact Subsingleton.elim _ _
  · have miss : v∉ordered G S := by simp [ordered,mem]
    simp [finish,List.idxOf_of_not_mem miss,ordered_eq,endpoint,mem,root_eq,canonical,localNetwork]

structure Table (G : Network n m) (c : Fin G.nE→Nat) (S : Finset (Fin G.nV))
    (tag : Fin G.nE→Bool→Terminal p q) where
  graph : Network p q
  cap : Fin graph.nE→Nat
  graph_eq : graph=canonical S tag
  cap_eq : HEq cap (localCap G c S tag)
  setupOps : Nat
  setupBound : setupOps≤64*(1+G.nV+G.nE)^2

/-- The index charges each tested vertex rank and retained endpoint.
The non-indexed bank selector is called once per doubled physical edge. -/
def prepare (G : Network n m) (c : Fin G.nE→Nat) (S : Finset (Fin G.nV))
    (tag : Fin G.nE→Bool→Terminal p q) : Table G c S tag := by
  let Q := canonical S tag
  let xs := ordered G S
  let rank := Vector.ofFn (fun v : Fin G.nV => locate v xs)
  let num (v : Fin G.nV) := rank[v.val].value
  have num_eq (v) : num v=xs.idxOf v := by simpa [num,rank] using (locate_eq v xs).1
  have live (v) : num v<S.card ↔ v∈S := by
    rw [num_eq]
    have card : xs.length=S.card := by simp [xs,ordered_eq]
    rw [←card,List.idxOf_lt_length_iff];simp [xs,ordered]
  let slots := Vector.ofFn (fun j : Fin Q.nE =>
    let z := (copyNumber G).symm j
    let u := (G.edge z.1).1
    let v := (G.edge z.1).2
    let t := tag z.1 z.2
    ((finish S tag (num u) t,finish S tag (num v) t),
     if num u<S.card ∨ num v<S.card then c z.1 else 0))
  let edge (j : Fin Q.nE) := slots[j.val].1
  let cap (j : Fin Q.nE) := slots[j.val].2
  have edges : edge=Q.edge := by
    funext j
    simp only [edge,slots,Vector.getElem_ofFn,Fin.eta,num_eq]
    exact Prod.ext (finish_eq ..) (finish_eq ..)
  have caps : cap=localCap G c S tag := by
    funext j
    simp only [cap,slots,Vector.getElem_ofFn,Fin.eta,localCap,live]
  have roots : root S tag=Q.terminal := funext (root_eq S tag)
  let H : Network p q := { Q with
    edge := edge
    terminal := root S tag
    terminal_injective := by rw [roots];exact Q.terminal_injective }
  have graph_eq : H=Q := by
    change {Q with edge:=edge}=Q
    rw [edges]
  let fee := G.nV*(1+S.card)+(∑ v : Fin G.nV,rank[v.val].ops)+
    2*G.nE*(16+4*(S.card+n+m))+G.nV+1
  refine ⟨H,cap,graph_eq,heq_of_eq caps,fee,?_⟩
  have ranks : ∑ v : Fin G.nV,rank[v.val].ops≤G.nV*S.card := by
    have bound (v) : (locate v xs).ops≤S.card := by simpa [xs,ordered_eq] using (locate_eq v xs).2
    simp only [rank,Vector.getElem_ofFn,Fin.eta]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun v _ => bound v)
  have banks : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have size : S.card≤G.nV := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  dsimp only [fee]
  have a := Nat.mul_le_mul_left G.nV size
  have b := Nat.mul_le_mul_left (2*G.nE) (by omega : 16+4*(S.card+n+m)≤16+8*G.nV)
  nlinarith only [ranks,a,b]

end Multiflow.DoubleClique.Island.Frozen.LocalNetworkIndex
