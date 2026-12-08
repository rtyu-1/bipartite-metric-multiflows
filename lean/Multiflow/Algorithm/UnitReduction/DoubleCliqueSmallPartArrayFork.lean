import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartArray
import Mathlib.Tactic.FinCases

namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver

open EdgePriceQuery ForkValueScan
open private portIndex portIndex_bijective from Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks
open private mapIndex linkFee connect_fee equalTables from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartArray
variable {r : Nat} {G : Network 2 r}

private def touches (p : Road G) (v : Fin G.nV) : Bool := p.left == v || p.right == v
private def far (p : Road G) (v : Fin G.nV) := if p.left=v then p.right else p.left
private def indices (rs : List (Road G)) (v : Fin G.nV) :=
  (List.finRange rs.length).filter fun e => touches (rs.get e) v

private theorem endpoints (rs : List (Road G)) (v : Fin G.nV) :
    ((rs.filterMap fun p => p.atLeft v).map Sigma.fst) =
      (indices rs v).map fun e => far (rs.get e) v := by
  have generic (ps : List (Road G)) : ((ps.filterMap fun p => p.atLeft v).map Sigma.fst) =
      (ps.filter fun p => touches p v).map fun p => far p v := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      by_cases l : p.left=v <;> by_cases w : p.right=v <;>
        simp [Road.atLeft,far,touches,l,w] at * <;> assumption
  rw [generic]
  have all : (List.finRange rs.length).map rs.get = rs := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_get rs
  conv_lhs => rw [← all]
  simp only [List.filter_map, List.map_map, Function.comp_def, indices]

private def forkOf (rs : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v)
    (loopless : ∀ p ∈ rs, p.left ≠ p.right) (size : (indices rs v).length=4) :
    FourFork (topology G rs) (fun _ => 1) v := by
  let ids := indices rs v
  let index (p : FourPorts) : Fin ids.length := Fin.cast size.symm (portIndex p)
  let arm (p : FourPorts) : Fin rs.length := ids.get (index p)
  let next (p : FourPorts) := far (rs.get (arm p)) v
  have mem (p) : (rs.get (arm p)).left=v ∨ (rs.get (arm p)).right=v := by
    have h : arm p ∈ ids := List.get_mem _ _
    simpa [ids,indices,touches] using h
  have nd := (List.nodup_finRange rs.length).filter (fun e => touches (rs.get e) v)
  refine ⟨ord,⟨arm,?_⟩,next,fun _ => rfl,?_,?_,?_⟩
  · intro i j eq
    have h := nd.get_inj_iff.mp eq
    exact portIndex_bijective.1 (Fin.ext (congrArg (fun k : Fin ids.length => k.val) h))
  · intro p
    have gap := loopless _ (List.get_mem rs (arm p))
    change (if (rs.get (arm p)).left=v then (rs.get (arm p)).right else (rs.get (arm p)).left) ≠ v
    split <;> rename_i h
    · exact fun e => gap (h.trans e.symm)
    · exact h
  · intro p
    by_cases h : (rs.get (arm p)).left = v
    · exact Or.inl (Prod.ext h (if_pos h).symm)
    · exact Or.inr (Prod.ext (if_neg h).symm ((mem p).resolve_left h))
  · intro e _ hit
    have hm : e ∈ ids := by simpa [ids,indices,touches,topology] using hit
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    obtain ⟨p,hp⟩ := portIndex_bijective.2 (Fin.cast size i)
    refine ⟨p,?_⟩
    exact (congrArg ids.get (Fin.ext (congrArg (fun z : Fin 4 => z.val) hp))).trans hi

private theorem old_charge (rs : List (Road G)) (v : Fin G.nV) (f : Pinned G) :
    (∑ j : Fin rs.length,
      if ForkRows.kept (G := topology G rs) (v := v) j then charge f (rs.get j) else 0) =
      ((rs.filter fun p => p.left != v && p.right != v).map (charge f)).sum := by
  let fee (p : Road G) := if p.left ≠ v ∧ p.right ≠ v then charge f p else 0
  have pick (ps : List (Road G)) : (ps.map fee).sum =
      ((ps.filter fun p => p.left != v && p.right != v).map (charge f)).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih => by_cases l : p.left=v <;> by_cases w : p.right=v <;> simp [fee,l,w,ih]
  exact (mapIndex rs fee).trans (pick rs)

private theorem fork_bill (rs : List (Road G)) (v : Fin G.nV)
    (P : FourFork (topology G rs) (fun _ => 1) v) (f : Pinned G) :
    bill (queryCapacity P) (show Pinned (queryGraph P) from f) =
      ((rs.filter fun p => p.left != v && p.right != v).map (charge f)).sum +
      siteDist (f.val (P.neighbor (0,false))) (f.val (P.neighbor (0,true))) +
      siteDist (f.val (P.neighbor (1,false))) (f.val (P.neighbor (1,true))) := by
  unfold bill edgeLength
  change (∑ e : Fin (rs.length+2), queryCapacity P e * _) = _
  rw [Fin.sum_univ_add, ← old_charge]
  simp only [queryCapacity,queryGraph,Fin.addCases_left,Fin.addCases_right,Nat.one_mul,
    Fin.sum_univ_two,add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    split <;> simp_all [charge,topology]
  · simp only [topology,Fin.addCases_right,Nat.one_mul]

private theorem value_of_bills (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat)
    (exactW : ∀ H, ExactValue H (W H)) (rs ps : List (Road G)) {v}
    (P : FourFork (topology G rs) (fun _ => 1) v)
    (fee : ∀ f : Pinned G, bill (queryCapacity P) (show Pinned (queryGraph P) from f) =
       (ps.map (charge f)).sum) :
    W (queryGraph P) (queryCapacity P) = W (topology G ps) (fun _ => 1) := by
  obtain ⟨f,hf,ef⟩ := exactW (queryGraph P) (queryCapacity P)
  obtain ⟨g,hg,eg⟩ := exactW (topology G ps) (fun _ => 1)
  have lo := (minimum_iff _ f).mp hf g
  have hi := (minimum_iff _ g).mp hg f
  rw [fee f,fee g] at lo
  rw [bill_roads,bill_roads] at hi
  rw [ef,eg,fee f,bill_roads]
  exact lo.antisymm hi

theorem four_choices (hr : 0 < r)
    (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat) (exactW : ∀ H, ExactValue H (W H))
    (rs : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v)
    (loopless : ∀ p ∈ rs, p.left ≠ p.right) (even : InnerEuler (topology G rs) (fun _ => 1))
    (a b c d : Σ u, Trail G v u) (ports : rs.filterMap (fun p => p.atLeft v) = [a,b,c,d]) :
    ∃ ps ∈ options rs v ord, W (topology G ps) (fun _ => 1) = W (topology G rs) (fun _ => 1) := by
  have ends := endpoints rs v
  rw [ports] at ends
  have size := congrArg List.length ends.symm
  simp only [List.length_map,List.length_cons,List.length_nil] at size
  let P := forkOf rs v ord loopless size
  have atSlot (i : Fin 4) :
      P.neighbor (CenterSplit.slot i) = ([a.1,b.1,c.1,d.1] : List (Fin G.nV)).get i := by
    have index : portIndex (CenterSplit.slot i) = i := by revert i; decide +kernel
    have h := congrArg (fun xs : List (Fin G.nV) => xs[i.val]?) ends
    simp only [List.getElem?_eq_getElem (by simp [size,i.isLt] :
      i.val < ((indices rs v).map fun e => far (rs.get e) v).length), List.getElem_map] at h
    change far (rs.get ((indices rs v).get (Fin.cast size.symm (portIndex (CenterSplit.slot i))))) v = _
    rw [index]
    apply Option.some.inj
    exact h.symm.trans (List.getElem?_eq_getElem i.isLt)
  obtain ⟨i,hit⟩ := TwoSide.SmallPartScan.euler_scan hr W exactW P (fun _ => rfl) even
  have chosen := choose_sound hit
  change W (queryGraph (P.permuted (permutation i))) (queryCapacity (P.permuted (permutation i))) =
    W (topology G rs) (fun _ => 1) at chosen
  let out := rs.filter fun p => p.left != v && p.right != v
  have left : P.neighbor (0,false) = a.1 := atSlot 0
  have upper : P.neighbor (0,true) = b.1 := atSlot 1
  have lower : P.neighbor (1,false) = c.1 := atSlot 2
  have right : P.neighbor (1,true) = d.1 := atSlot 3
  have candidate (x y z t : Σ u, Trail G v u) (j : Fin 3)
      (x0 : (P.permuted (permutation j)).neighbor (0,false) = x.1)
      (y0 : (P.permuted (permutation j)).neighbor (0,true) = y.1)
      (z0 : (P.permuted (permutation j)).neighbor (1,false) = z.1)
      (t0 : (P.permuted (permutation j)).neighbor (1,true) = t.1) :
      W (queryGraph (P.permuted (permutation j))) (queryCapacity (P.permuted (permutation j))) =
      W (topology G (out ++ connect ord x y ++ connect ord z t)) (fun _ => 1) := by
    apply value_of_bills W exactW rs
    intro f
    rw [fork_bill,x0,y0,z0,t0]
    simpa only [charge,linkFee,List.map_append,List.sum_append,out] using
      congrArg₂ (fun (k l : Nat) => (out.map (charge f)).sum+k+l)
        (connect_fee f.val ord x y).symm (connect_fee f.val ord z t).symm
  fin_cases i
  · exact ⟨_,by simp [options,ports,out],(candidate a b c d 0 left upper lower right).symm.trans chosen⟩
  · exact ⟨_,by simp [options,ports,out],(candidate a c b d 1 left lower upper right).symm.trans chosen⟩
  · have h := candidate a d c b 2 left right lower upper
    have symmetry : W (topology G (out ++ connect ord a d ++ connect ord b c)) (fun _ => 1) =
        W (topology G (out ++ connect ord a d ++ connect ord c b)) (fun _ => 1) := by
      apply equalTables W exactW
      all_goals intro f; use f
      all_goals simp only [List.map_append,List.sum_append]
      all_goals change _ + ((connect _ _ _).map (linkFee f.val)).sum ≤ _ + ((connect _ _ _).map (linkFee f.val)).sum
      all_goals rw [connect_fee,connect_fee,siteDist_symm]
    exact ⟨_,by simp [options,ports,out],symmetry.trans (h.symm.trans chosen)⟩

end Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
