import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenConnectivity
import Multiflow.Algorithm.PathRecovery.DoubleCliqueDirectPeelRecovery

/-! Label the ordinary components of the live graph and store the owner of
each physical slot. Terminals may occur in several components. The positive
edges of different bins are disjoint, including parallel records. -/
namespace Multiflow.DoubleClique.Island.OrdinaryBins
open CutParity OptimizedPricing.SparseNewton.Prepared
open private pass label links preserves pass_cells from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

structure Bins (G : Network n m) (c : Fin G.nE→ℕ) where
  group : Fin G.nV→Fin G.nV
  owner : Fin G.nE→Fin G.nV
  ids : List (Fin G.nV)
  distinct : ids.Nodup
  membership : ∀ q,q∈ids ↔ ∃ e,0<c e ∧ owner e=q
  incident : ∀ e,0<c e → ∀ x,Ordinary G x → (G.edge e).1=x ∨ (G.edge e).2=x → group x=owner e
  path : ∀ q u v,group u=q → group v=q → Relation.ReflTransGen
    (OrdinaryLink G (fun i => if owner i=q then c i else 0)) u v

def prepare (G : Network n m) (c : Fin G.nE→ℕ) : Multiflow.AlgorithmArithmeticSparse.Work (Bins G c) := by
  let own := ownerTable G
  let es := (ordinaryList G own.value).filter fun e => 0<c e
  let result := pass G es
  let group := label result.1
  let owners := Vector.ofFn fun e => if own.value[(G.edge e).1.val].isNone then group (G.edge e).1 else group (G.edge e).2
  let owner (e : Fin G.nE) := owners[e.val]
  let live := (List.finRange G.nE).filter fun e => 0<c e
  let keys := (live.map owner).dedup
  have readOwner (e) : owner e=if own.value[(G.edge e).1.val].isNone then group (G.edge e).1 else group (G.edge e).2 :=
    Vector.getElem_ofFn e.isLt
  have kept (e) : e∈es ↔ IsOrdinaryEdge G e ∧ 0<c e := by
    simp only [es,List.mem_filter,decide_eq_true_eq]
    exact and_congr_left fun _ => ordinaryList_spec e
  have none (v : Fin G.nV) : own.value[v.val]=none ↔ Ordinary G v := by
    exact (owner_none G v).trans (by simp [Ordinary,eq_comm])
  have inc (e) (pos : 0<c e) (x) (ord : Ordinary G x)
      (adj : (G.edge e).1=x ∨ (G.edge e).2=x) : group x=owner e := by
    rw [readOwner]
    rcases adj with left|right
    · rw [left,(none x).mpr ord]; rfl
    · rw [←right] at ord ⊢
      by_cases fst : Ordinary G (G.edge e).1
      · rw [(none _).mpr fst]
        exact (links es e ((kept e).mpr ⟨⟨fst,ord⟩,pos⟩)).symm
      · cases h : own.value[(G.edge e).1.val] with
        | none => exact (fst ((none _).mp h)).elim
        | some t => rfl
  refine ⟨⟨group,owner,keys,List.nodup_dedup _,fun q => by simp [keys,live],inc,?_⟩,
    own.ops+result.2+8*(G.nE+1)^2+4*G.nV⟩
  intro q u v hu hv
  let d := fun i => if owner i=q then c i else 0
  let reached := fun w => group w=q ∧ Relation.ReflTransGen (OrdinaryLink G d) u w
  have edge (e) (inSet : e∈es) : reached (G.edge e).1=reached (G.edge e).2 := by
    obtain ⟨ord,pos⟩ := (kept e).mp inSet
    have left := inc e pos _ ord.1 (.inl rfl)
    have right := inc e pos _ ord.2 (.inr rfl)
    by_cases here : owner e=q
    · have live : 0<d e := by simpa [d,here] using pos
      exact propext ⟨fun h => ⟨right.trans here,h.2.tail ⟨e,.inl rfl,live,ord.1,ord.2⟩⟩,
        fun h => ⟨left.trans here,h.2.tail ⟨e,.inr rfl,live,ord.2,ord.1⟩⟩⟩
    · exact propext ⟨fun h => (here (left.symm.trans h.1)).elim,fun h => (here (right.symm.trans h.1)).elim⟩
  have eq : reached u=reached v := (preserves reached es edge u).symm.trans
    ((congrArg reached (hu.trans hv.symm)).trans (preserves reached es edge v))
  exact (Eq.mp eq ⟨hu,.refl⟩).2

theorem prepare_ops (G : Network n m) (c : Fin G.nE→ℕ) :
    (prepare G c).ops≤G.nV*(n+m)+(G.nE+1)*G.nV+8*(G.nE+1)^2+4*G.nV := by
  let es := (ordinaryList G (ownerTable G).value).filter fun e => 0<c e
  have len : es.length≤G.nE := by
    exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans_eq List.length_finRange)
  change (ownerTable G).ops+(pass G es).2+_+_≤_
  rw [pass_cells]
  gcongr
  exact owner_table_ops G

namespace Bins
variable (B : Bins G c)

def mask (q : Fin G.nV) (e : Fin G.nE) := if B.owner e=q then c e else 0

theorem ids_le : B.ids.length≤G.nV := by
  have h := Finset.card_le_univ B.ids.toFinset
  simpa [List.toFinset_card_of_nodup B.distinct] using h

theorem sum_masks (e : Fin G.nE) : (B.ids.map (fun q => B.mask q e)).sum=c e := by
  rw [←List.sum_toFinset _ B.distinct]
  by_cases pos : 0<c e
  · have mem := (B.membership (B.owner e)).mpr ⟨e,pos,rfl⟩
    simpa [mask,mem,eq_comm] using Finset.sum_ite_eq' B.ids.toFinset (B.owner e) (fun _ => c e)
  · simp [mask,Nat.eq_zero_of_not_pos pos]

theorem masked_degree (q : Fin G.nV) (v : Fin G.nV) (ord : Ordinary G v) :
    degree G (B.mask q) v=if B.group v=q then degree G c v else 0 := by
  by_cases here : B.group v=q
  · rw [if_pos here]
    apply Finset.sum_congr rfl
    intro e _
    by_cases pos : 0<c e
    · by_cases meet : (G.edge e).1=v ∨ (G.edge e).2=v
      · simp [mask,((B.incident e pos v ord meet).symm.trans here)]
      · simp only [not_or] at meet; simp [meet.1,meet.2]
    · simp [mask,Nat.eq_zero_of_not_pos pos]
  · rw [if_neg here]
    apply Finset.sum_eq_zero
    intro e _
    by_cases pos : 0<c e
    · by_cases meet : (G.edge e).1=v ∨ (G.edge e).2=v
      · have off : B.owner e≠q := fun h => here ((B.incident e pos v ord meet).trans h)
        simp [mask,off]
      · simp only [not_or] at meet; simp [meet.1,meet.2]
    · simp [mask,Nat.eq_zero_of_not_pos pos]

theorem group_of_degree (q : Fin G.nV) (v : Fin G.nV) (ord : Ordinary G v) (live : 0<degree G (B.mask q) v) :
    B.group v=q := by
  by_contra away
  simp [B.masked_degree q v ord,away] at live

theorem normal (unit : ∀e,c e≤1) (degrees : ∀ x,Ordinary G x → degree G c x=4) (q : Fin G.nV) :
    (∀e,B.mask q e≤1) ∧ ∀ v,Ordinary G v → degree G (B.mask q) v=0 ∨ degree G (B.mask q) v=4 := by
  constructor
  · intro e; unfold mask; split <;> first | exact unit _ | decide
  · intro v ord
    rw [B.masked_degree q v ord,degrees v ord]; split <;> simp

end Bins
end Multiflow.DoubleClique.Island.OrdinaryBins
