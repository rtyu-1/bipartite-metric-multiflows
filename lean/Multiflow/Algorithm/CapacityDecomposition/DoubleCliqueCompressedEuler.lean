import Multiflow.Complexity.Recursion.DoubleCliqueShortcutWork

/-! The compressed unit graph has the same degree parity as the actual
residual capacity at each vertex, including vertices incident with loops. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly
open private slot residual_interval from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels

variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2)

theorem shared_add_full (pos : 0<D) (e : Fin G.nE) :
    shared G D ps parity e + (∑ j : Channel n m, numerator G (ReserveCore.tails D ps) (e,j) / D) =
      ReserveCore.core D ps parity e := by
  apply Nat.sub_add_cancel
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (fun j _ => Nat.div_mul_le_self (numerator G (ReserveCore.tails D ps) (e,j)) D)).trans
  rw [edge_numerators]
  have f := (residual_interval G D pos ps parity e).1
  rw [edge_flow,div_le_iff₀ (show 0 < (D : ℚ) by exact_mod_cast pos)] at f
  exact_mod_cast f

private def incidence {V : Type*} [DecidableEq V] (v w : V) : ℕ := if w=v then 1 else 0

private def countEnds (v : Fin G.nV) (ends : Fin G.nE → Fin G.nV × Fin G.nV) (e : Fin G.nE) :=
  incidence v (ends e).1 + incidence v (ends e).2

private theorem shared_degree (v : Fin G.nV) :
    ((sharedParents G D ps parity).map (countEnds G v G.edge)).sum = degree G (shared G D ps parity) v := by
  let E := @finSigmaFinEquiv G.nE (shared G D ps parity)
  change ((List.ofFn (fun i => (E.symm i).1)).map _).sum = _
  rw [List.map_ofFn,Fin.sum_ofFn]
  apply (E.symm.sum_comp (fun x : SharedSlot G D ps parity => countEnds G v G.edge x.1)).trans
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (G.edge e).1=v <;> by_cases j : (G.edge e).2=v <;>
    simp [countEnds,incidence,h,j,Nat.mul_two]

private theorem weighted_degree (v : Fin G.nV) (pos : 0<D) :
    degree G (ReserveCore.core D ps parity) v = degree G (shared G D ps parity) v +
      ∑ i : Bundle G, (incidence v (incoming G i).1 + incidence v (outgoing G i).1) * fullWidth G D ps i := by
  rw [← (slot G).sum_comp (fun i => (incidence v (incoming G i).1 + incidence v (outgoing G i).1) * fullWidth G D ps i)]
  change _ = degree G _ v + ∑ a : Fin G.nE × Channel n m,
    (incidence v (incoming G (slot G a)).1 + incidence v (outgoing G (slot G a)).1) * fullWidth G D ps (slot G a)
  rw [Fintype.sum_prod_type]
  unfold degree
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let w (j : Channel n m) := numerator G (ReserveCore.tails D ps) (e,j) / D
  have each (j : Channel n m) :
      (incidence v (incoming G (slot G (e,j))).1 + incidence v (outgoing G (slot G (e,j))).1) *
        fullWidth G D ps (slot G (e,j)) = countEnds G v G.edge e * w j := by
    cases h : j.2 <;> simp [w,countEnds,incoming,outgoing,LaneCount.source,LaneCount.target,fullWidth,h,Nat.add_comm]
  simp only [each,← Finset.mul_sum]
  have eq := shared_add_full G D ps parity pos e
  change shared G D ps parity e + (∑ j,w j) = _ at eq
  by_cases h : (G.edge e).1=v <;> by_cases j : (G.edge e).2=v <;>
    simp [countEnds,incidence,h,j,Nat.two_mul] <;> omega

private theorem child_degree (v : Fin G.nV) :
    degree (compressed G D ps parity) (fun _ => 1) v = degree G (shared G D ps parity) v +
      ((shortcuts G D ps).map fun r => incidence v r.dst + incidence v r.src).sum := by
  let points := (sharedParents G D ps parity).map G.edge ++ (shortcuts G D ps).map (fun r => (r.src,r.dst))
  let val (p : Fin G.nV × Fin G.nV) := incidence v p.1 + incidence v p.2
  change (∑ i : Fin points.length, val (points.get i)) = _
  change (∑ i : Fin points.length, val points[i.val]) = _
  rw [←Fin.sum_ofFn, List.ofFn_getElem_eq_map]
  rw [←shared_degree G D ps parity v]
  simp [points,val,countEnds,List.map_map,Function.comp_def,Nat.add_comm]
  rw [←List.sum_map_add]; rfl

private theorem signed_list {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map (fun a => (f a : ℝ)-(g a : ℝ))).sum = ((l.map f).sum : ℕ) - (((l.map g).sum : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add]; ring

/-- Deleting internal full-chain pairings changes incidence in pairs.
The equality holds at terminals as well as ordinary vertices. -/
theorem compressed_degree_mod (pos : 0<D) (v : Fin G.nV) :
    degree (compressed G D ps parity) (fun _ => 1) v % 2 =
      degree G (ReserveCore.core D ps parity) v % 2 := by
  rw [child_degree,weighted_degree G D ps parity v pos]
  let src (r : Shortcut G D ps) := incidence v r.src
  let dst (r : Shortcut G D ps) := incidence v r.dst
  let incomingCount (i : Bundle G) := incidence v (incoming G i).1 * fullWidth G D ps i
  let outgoingCount (i : Bundle G) := incidence v (outgoing G i).1 * fullWidth G D ps i
  have w := shortcut_work G D ps (fun _ a => (incidence v a : ℝ))
  have w' : ((∑ i,incomingCount i : ℕ) : ℝ) - ((∑ i,outgoingCount i : ℕ) : ℝ) =
      (((shortcuts G D ps).map dst).sum : ℕ) - ((((shortcuts G D ps).map src).sum : ℕ) : ℝ) := by
    rw [←signed_list]
    simpa only [incomingCount,outgoingCount,dst,src,Nat.cast_sum,Nat.cast_mul,sub_mul,Finset.sum_sub_distrib] using w
  have eq : (∑ i,incomingCount i) + ((shortcuts G D ps).map src).sum =
      (∑ i,outgoingCount i) + ((shortcuts G D ps).map dst).sum := by
    have h : ((∑ i,incomingCount i : ℕ) : ℝ) + (((shortcuts G D ps).map src).sum : ℕ) =
        ((∑ i,outgoingCount i : ℕ) : ℝ) + (((shortcuts G D ps).map dst).sum : ℕ) := by linarith
    exact_mod_cast h
  simp only [List.sum_map_add,add_mul,Finset.sum_add_distrib]
  change (_ + (((shortcuts G D ps).map dst).sum + ((shortcuts G D ps).map src).sum)) % 2 =
    (_ + ((∑ i,incomingCount i) + (∑ i,outgoingCount i))) % 2
  omega

theorem compressed_innerEuler (pos : 0<D) (h : InnerEuler G (ReserveCore.core D ps parity)) :
    InnerEuler (compressed G D ps parity) (fun _ => 1) := by
  intro v ordinary
  rw [Nat.even_iff,compressed_degree_mod G D ps parity pos]
  exact Nat.even_iff.mp (h v ordinary)

theorem piece_compressed_euler {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    InnerEuler (compressed G g.den g.paths g.parity) (fun _ => 1) :=
  compressed_innerEuler G _ _ _ (GeneratorCore.commonDen_pos _) (g.residual_spec adm).2.1

end Multiflow.DoubleClique.GeneratorChannels
