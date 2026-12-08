import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets

/-! Restore a multiflow after lossless splitting at an ordinary vertex. -/
namespace Multiflow.DoubleClique.Island
open Sewing CornerPackets

variable {n m : ℕ} {G H : Network n m}

/-- Realize each physical edge of a reduced network by a walk before
reduction, with the true endpoints fixed. -/
structure WalkExpansion (G H : Network n m) where
  vertex : Fin H.nV → Fin G.nV
  terminal : ∀ t, vertex (H.terminal t) = G.terminal t
  edge (j : Fin H.nE) : Walk G (vertex (H.edge j).1) (vertex (H.edge j).2)

namespace WalkExpansion
variable (L : WalkExpansion G H)

def traversals (j : Fin H.nE) (f : Fin G.nE) : ℕ :=
  (L.edge j).price (fun e => if e = f then 1 else 0)

private theorem single {i j} (e : Fin H.nE) (h : H.Joins e i j) :
    ∃ w : Walk G (L.vertex i) (L.vertex j), ∀ l, w.price l = (L.edge e).price l := by
  rcases h with h | h
  · obtain rfl : (H.edge e).1 = i := congrArg Prod.fst h
    obtain rfl : (H.edge e).2 = j := congrArg Prod.snd h
    exact ⟨L.edge e,fun _ => rfl⟩
  · obtain rfl : (H.edge e).2 = i := congrArg Prod.snd h
    obtain rfl : (H.edge e).1 = j := congrArg Prod.fst h
    exact ⟨(L.edge e).reverse,fun _ => Walk.price_reverse _ _⟩

private theorem walk {u v} (xs : List (Fin H.nE × Fin H.nV)) (h : H.WalksTo u xs v) :
    ∃ w : Walk G (L.vertex u) (L.vertex v),
      ∀ l, w.price l = (xs.map fun z => (L.edge z.1).price l).sum := by
  induction xs generalizing u with
  | nil =>
    subst_vars
    exact ⟨.nil _,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := L.single x.1 h.1
    obtain ⟨b,hb⟩ := ih h.2
    exact ⟨a.append b,fun l => by simp [ha,hb]⟩

private theorem packet (p : Route H) :
    ∃ R : List (Route G),
      (∀ f, bill R f ≤ ∑ j, hit p j * L.traversals j f) ∧ score p ≤ (R.map score).sum := by
  have routeWalk := L.walk p.steps p.walksTo
  rw [L.terminal,L.terminal] at routeWalk
  obtain ⟨w, hw⟩ := routeWalk
  apply packet_of_walk w
  intro f
  rw [hw]
  let ids := p.steps.map Prod.fst
  let a := fun j => L.traversals j f
  have nd : ids.Nodup := edges_nodup _ p.walksTo p.simple
  have eq : (p.steps.map fun z => (L.edge z.1).price (fun e => if e = f then 1 else 0)).sum =
      (ids.map a).sum := by simp [ids,a,traversals,List.map_map,Function.comp_def]
  rw [eq, ← List.sum_toFinset _ nd]
  apply le_of_eq
  have used : ids.toFinset = Finset.univ.filter (fun j => p.uses j = true) := by
    ext j
    simp [ids,Route.uses]
  rw [used, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.uses j = true <;> simp [hit, h, a]

private theorem packet_list (P : List (Route H)) :
    ∃ R : List (Route G), (∀ f, bill R f ≤ ∑ j, (P.map (hit · j)).sum * L.traversals j f) ∧
      (P.map score).sum ≤ (R.map score).sum := by
  induction P with
  | nil => exact ⟨[],by simp [bill],by simp⟩
  | cons p ps ih =>
    obtain ⟨a,ha,sa⟩ := L.packet p
    obtain ⟨b,hb,sb⟩ := ih
    refine ⟨a++b,fun f => ?_,by simpa using Nat.add_le_add sa sb⟩
    have le := Nat.add_le_add (ha f) (hb f)
    simpa [bill,List.count_append,Nat.add_mul,Finset.sum_add_distrib] using le

/-- Capacity accounting and tightness are enough for grid restoration.
Expansion may repeat an ordinary vertex, including the split vertex:
erasing loops and splitting at any intermediate terminal only improves
the objective and can only reduce physical edge use. -/
theorem gridOpt {k : ℕ} (hk : 0 < k) (c : Fin G.nE → ℕ) (d : Fin H.nE → ℕ)
    (capacity : ∀ f, ∑ j, d j * L.traversals j f ≤ c f)
    (F : Stock H) (valid : Feasible H d F) (grid : OnGrid k F)
    (l : Fin G.nE → ℝ) (adm : Admissible G l) (lossless : dualCost G c l ≤ value F) :
    GridOpt G c k := by
  obtain ⟨P,_,loads,reward⟩ := grid_edge_copies hk F grid
  obtain ⟨R,cap,gain⟩ := L.packet_list P
  apply gridOpt_of_unitPacket hk c R l adm
  · intro f
    apply (cap f).trans
    have each (j : Fin H.nE) : (P.map (hit · j)).sum ≤ k * d j := by
      have cnt (ps : List (Route H)) : (ps.map (hit · j)).sum = (ps.filter (·.uses j)).length := by
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          by_cases h : p.uses j = true <;> simp [hit,h,Nat.add_comm] at ih ⊢ <;> exact ih
      rw [cnt]
      exact_mod_cast (loads j).le.trans (mul_le_mul_of_nonneg_left (valid.2 j) (Nat.cast_nonneg k))
    calc
      _ ≤ ∑ j, (k * d j) * L.traversals j f :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (each j)
      _ = k * (∑ j, d j * L.traversals j f) := by simp [Nat.mul_assoc,Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (capacity f)
  · exact ((mul_le_mul_of_nonneg_left lossless (Nat.cast_nonneg k)).trans_eq reward.symm).trans
      (by exact_mod_cast gain)

end WalkExpansion
end Multiflow.DoubleClique.Island
