import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports
import Multiflow.Complexity.Arithmetic.DoubleCliqueUnitCopyRead
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend

/-! Transfer an accepted local primal-dual report through unit edge
compaction. Live prices and ordered physical paths are copied verbatim.
Each zero-capacity slot gets price twice the existing denominator. -/
namespace Multiflow.DoubleClique.Island.Frozen.UnitEdgeReport
open UnitCopyRead GeneratorAssembly RawPaths OutputCheck
open private ids parent_eq table readParent from Multiflow.Complexity.Arithmetic.DoubleCliqueUnitCopyRead
open private parsed_positive from Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend
open UnitExpansion (mapSteps)
variable {n m : ℕ} (G : Network n m) (c : Fin G.nE→ℕ)

private theorem parent_pos (j : Fin (graph G c).nE) : 0<c (parent G c j) := by
  rw [parent_eq]
  exact Nat.zero_lt_of_lt (ids G c j).2.isLt

private def slot (e : Fin G.nE) (p : 0<c e) : Fin (graph G c).nE := (ids G c).symm ⟨e,⟨0,p⟩⟩

private theorem slot_ok (e : Fin G.nE) (p : 0<c e) : parent G c (slot G c e p)=e := by
  simp [slot,parent_eq]

private theorem injective (unit : ∀ e,c e≤1) : Function.Injective (parent G c) := by
  intro i j same
  rw [parent_eq,parent_eq] at same
  apply (ids G c).injective
  have ext {a b : Copy G c} (h : a.1=b.1) : a=b := by
    rcases a with ⟨e,x⟩
    rcases b with ⟨f,y⟩
    dsimp only at h
    subst f
    have eq : x=y := Fin.ext (by have := unit e;have := x.isLt;have := y.isLt;omega)
    rw [eq]
  exact ext same

private theorem sum_live {α : Type*} [AddCommMonoid α] (unit : ∀ e,c e≤1)
    (f : Fin G.nE→α) (z : ∀ e,c e=0 → f e=0) :
    (∑ j : Fin (graph G c).nE,f (parent G c j))=∑ e,f e := by
  simp_rw [parent_eq]
  apply ((ids G c).sum_comp (fun x => f x.1)).trans
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  rcases Nat.eq_zero_or_pos (c e) with h|p
  · simp [h,z e h]
  · simp [(unit e).antisymm p]

private def scatter (L : Fin (graph G c).nE→ℕ) (den : ℕ) (xs : List (Fin (graph G c).nE)) :=
  let parentTable := table G c
  xs.foldl (fun a j => a.set (readParent G c parentTable j).val (L j)) (Vector.replicate G.nE (2*den))

def prices (L : Fin (graph G c).nE→ℕ) (den : ℕ) := scatter G c L den (List.finRange (graph G c).nE)

private theorem price_keep (unit : ∀ e,c e≤1) (L : Fin (graph G c).nE→ℕ) (den : ℕ) (j : Fin (graph G c).nE) :
    (prices G c L den)[(parent G c j).val]=L j := by
  let fold := fun (xs : List (Fin (graph G c).nE)) (a : Vector ℕ G.nE) =>
    xs.foldl (fun b i => b.set (parent G c i).val (L i)) a
  have ledger (xs : List (Fin (graph G c).nE)) (a : Vector ℕ G.nE) :
      (fold xs a)[(parent G c j).val] = if j∈xs then L j else a[(parent G c j).val] := by
    induction xs generalizing a with
    | nil => simp [fold]
    | cons i xs ih =>
      change (fold xs (a.set (parent G c i).val (L i)))[(parent G c j).val]=_
      rw [ih,Vector.getElem_set]
      by_cases eq : i=j
      · simp [eq]
      · have ne : (parent G c i).val ≠ (parent G c j).val := fun h => eq (injective G c unit (Fin.ext h))
        simp [ne,Ne.symm eq]
  simpa [prices,scatter,fold] using ledger (List.finRange _) (Vector.replicate G.nE (2*den))

private theorem price_drop (L : Fin (graph G c).nE→ℕ) (den : ℕ) (e : Fin G.nE) (dead : c e=0) :
    (prices G c L den)[e.val]=2*den := by
  have lock (xs : List (Fin (graph G c).nE)) (a : Vector ℕ G.nE) :
      (xs.foldl (fun b i => b.set (parent G c i).val (L i)) a)[e.val]=a[e.val] := by
    induction xs generalizing a with
    | nil => rfl
    | cons i xs ih =>
      have ne : (parent G c i).val ≠ e.val := fun h => (parent_pos G c i).ne' ((Fin.ext h : parent G c i=e) ▸ dead)
      simp [List.foldl_cons,ih,Vector.getElem_set,ne]
  simpa [prices,scatter] using lock (List.finRange _) (Vector.replicate G.nE (2*den))

private theorem lift_walk (xs : List (Fin G.nE × Fin G.nV)) {u v} (hw : G.WalksTo u xs v)
    (active : ∀ e∈xs.map Prod.fst,0<c e) :
    ∃ ys : List (Fin (graph G c).nE × Fin G.nV), (graph G c).WalksTo u ys v ∧ mapSteps (parent G c) ys=xs := by
  induction xs generalizing u with
  | nil => exact ⟨[],hw,rfl⟩
  | cons z xs ih =>
    obtain ⟨ys,ht,hy⟩ := ih hw.2 (fun e he => active e (.tail _ he))
    let j := slot G c z.1 (active _ List.mem_cons_self)
    have eq : parent G c j=z.1 := slot_ok G c _ _
    refine ⟨(j,z.2)::ys,⟨?_,ht⟩,?_⟩
    · change (G.edge (parent G c j)=_ ∨ G.edge (parent G c j)=_)
      rw [eq]
      exact hw.1
    · change (parent G c j,z.2)::mapSteps (parent G c) ys=z::xs
      simp [eq,hy]

private theorem lifts (p : Route G) (active : ∀ e,p.uses e=true → 0<c e) :
    ∃ q : Route (graph G c),project G c q=p := by
  rcases p with ⟨s,t,ne,xs,hw,hs,hi⟩
  obtain ⟨ys,walk,h⟩ := lift_walk G c xs hw (fun e he => active e (List.contains_iff_mem.mpr he))
  subst xs
  let q : Route (graph G c) := ⟨s,t,ne,ys,walk,by simpa using hs,by simpa using hi⟩
  exact ⟨q,rfl⟩

private theorem used (unit : ∀ e,c e≤1) (q : Route (graph G c)) (j) :
    (project G c q).uses (parent G c j)=q.uses j := by
  apply Bool.eq_iff_iff.mpr
  change ((mapSteps (parent G c) q.steps).map Prod.fst).contains _=true ↔ _
  simp only [Route.uses,UnitExpansion.mapSteps_edges,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨i,hi,eq⟩
    exact injective G c unit eq ▸ hi
  · intro h
    exact ⟨j,h,rfl⟩

theorem admissible (unit : ∀ e,c e≤1) (L : Fin (graph G c).nE→ℕ) (den : ℕ) (pos : 0<den)
    (adm : Admissible (graph G c) (fun j => (L j:ℝ)/den)) :
    Admissible G (fun e => ((prices G c L den)[e.val]:ℝ)/den) := by
  let D := fun e : Fin G.nE => ((prices G c L den)[e.val]:ℝ)/den
  have nonneg (e) : 0≤D e := by dsimp [D];positivity
  refine ⟨nonneg,fun p => ?_⟩
  by_cases all : ∀ e,p.uses e=true → 0<c e
  · obtain ⟨q,eq⟩ := lifts G c p all
    have same : pathLength (fun e => (L e:ℝ)/den) q=pathLength D p := by
      unfold pathLength
      rw [←sum_live G c unit (fun e => if p.uses e then D e else 0) (by
        intro e dead
        cases h : p.uses e
        · simp [h]
        · exact ((all e h).ne' dead).elim)]
      simp only [←eq,used G c unit,D,price_keep G c unit]
    rw [←eq] at same ⊢
    exact (adm.2 q).trans_eq same
  · push_neg at all
    obtain ⟨e,hit,dead⟩ := all
    have len : D e=2 := by
      simp [D,price_drop G c L den e (by omega),Nat.cast_ne_zero.mpr pos.ne']
    have lower := Finset.single_le_sum (f:=fun j => if p.uses j then D j else 0)
      (s:=Finset.univ) (fun i _ => by change (0:ℝ) ≤ (if p.uses i then D i else 0); split <;> simp [nonneg]) (Finset.mem_univ e)
    have bound : dist p.src p.dst≤2 := by cases p.src <;> cases p.dst <;> simp [dist] <;> split <;> decide
    exact (show (dist p.src p.dst:ℝ)≤2 by exact_mod_cast bound).trans (by simpa only [hit,if_true,len] using lower)

private theorem numerator_eq (unit : ∀ e,c e≤1) (L : Fin (graph G c).nE→ℕ) (den : ℕ) :
    numerator G c (fun e => (prices G c L den)[e.val])=numerator (graph G c) (fun _ => 1) L := by
  unfold numerator
  rw [←sum_live G c unit (fun e => (prices G c L den)[e.val]*c e) (by intro e h;simp [h])]
  simp only [price_keep G c unit,fun j => (unit _).antisymm (parent_pos G c j),mul_one]

private theorem merged_positive (r : LocalReports.Checked (graph G c) (fun _ => 1)) :
    ∀ z∈mergeCopies G c r.val.counts,0<z.2 := by
  intro z hz
  rw [mergeCopies_eq] at hz
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hz
  exact parsed_positive (r.val.accepted _ r.property).1 w mem

/-- A single scatter of the compact price vector and one row map. The
result's computational data refer only to the original real edge IDs. -/
def recover (unit : ∀ e,c e≤1) (r : LocalReports.Checked (graph G c) (fun _ => 1)) :
    LocalReports.Checked G c := by
  let den := r.val.denominator
  let L := r.val.prices
  let table := prices G c L den
  let qs := r.val.counts
  let ps := mergeCopies G c qs
  let out : Report G := ⟨ps.map render,den,fun e => table[e.val]⟩
  refine ⟨out,?_⟩
  obtain ⟨parse,best⟩ := r.val.accepted _ r.property
  have pos : ∀ x∈ps,0<x.2 := merged_positive G c r
  have old := r.property
  change OutputCheck.check _ _ 1 _ den L=true at old
  simp only [OutputCheck.check,parse,Bool.and_eq_true_iff,decide_eq_true_eq] at old
  obtain ⟨⟨⟨_,hd⟩,score⟩,lengths⟩ := old
  have valid := admissible G c unit L den hd (checkLengths_sound _ _ hd _ lengths)
  have cap := (merge_opt G c qs best).1
  have fit : checkCapacity c 1 ps=true := by
    apply decide_eq_true
    refine ⟨by decide,fun e => ?_⟩
    simpa [load_interpret] using cap.2 e
  have gain : rewardUnits ps=rewardUnits qs := by
    simp only [ps,mergeCopies_eq,rewardUnits,List.map_map,Function.comp_def]
    rfl
  simp only [Report.check,OutputCheck.check,out,parse_of_render ps pos,fit,Bool.true_and,
    decide_eq_true_eq,Bool.and_eq_true_iff,table,numerator_eq G c unit,gain,qs]
  exact ⟨⟨hd,score⟩,checkLengths_complete (G:=G) den hd _ valid⟩

theorem recover_rows (unit : ∀ e,c e≤1) (r : LocalReports.Checked (graph G c) (fun _ => 1)) :
    (recover G c unit r).val.rows=(mergeCopies G c r.val.counts).map render := rfl

theorem recover_counts (unit : ∀ e,c e≤1) (r : LocalReports.Checked (graph G c) (fun _ => 1)) :
    (recover G c unit r).val.counts=mergeCopies G c r.val.counts := by
  change (parse G ((mergeCopies G c r.val.counts).map render)).getD []=_
  rw [parse_of_render _ (merged_positive G c r)]
  rfl

end Multiflow.DoubleClique.Island.Frozen.UnitEdgeReport
