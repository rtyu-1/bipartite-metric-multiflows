import Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
import Batteries.Tactic.OpenPrivate

/-! Transfer path stocks through switches, including paths that meet extra true terminals.
Each route packet has edge multiplicity at most one after erasing cycles before cutting. -/
namespace Multiflow.DoubleClique.FourValent

open Multiflow.DegreeFour (Reach)
open Island
open private total total_mono load_packetStock value_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock

variable {n m : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}

private def charge (p : Route G) : Option (Fin G.nE) → ℕ
  | none => 0
  | some e => if p.uses e then 1 else 0

private theorem packet_of_reach (owner : Fin H.nE → Option (Fin G.nE)) (p : Route G)
    (r : Reach H.edge (fun f => ∃ e, owner f = some e ∧ p.uses e)
      (H.terminal p.src) (H.terminal p.dst)) :
    ∃ R : List (Route H), dist p.src p.dst ≤ packetReward R ∧
      ∀ f, packetHits R f ≤ charge p (owner f) := by
  obtain ⟨xs,hw,hs⟩ := to_walk r
  obtain ⟨ys,hy,nd,yx⟩ := Sewing.erase_walk xs hw
  obtain ⟨R,sub,gain⟩ := Sewing.routes_of_walk p.src p.dst ys hy
  refine ⟨R,gain,?_⟩
  intro f
  let es := (R.flatMap Route.steps).map Prod.fst
  have msub := sub.map Prod.fst
  have simple := (edges_nodup _ hy nd).sublist msub
  change es.count f ≤ _
  by_cases mem : f ∈ es
  · obtain ⟨e,eq,use⟩ := hs f ((yx.map Prod.fst).subset (msub.subset mem))
    simpa [eq,charge,use] using List.nodup_iff_count_le_one.mp simple f
  · simp [List.count_eq_zero_of_not_mem mem]

private theorem total_charge (F : Stock G) (o : Option (Fin G.nE)) :
    total F (fun p => (charge p o : ℝ)) = o.elim 0 (load F) := by
  cases o with
  | none => simp [charge,total]
  | some e =>
    induction F with
    | nil => simp [total,load]
    | cons z F ih =>
      change (charge z.1 (some e) : ℝ) * z.2 + total F (fun p => (charge p (some e) : ℝ)) =
        (if z.1.uses e then z.2 else 0) + load F e
      simp only [Option.elim] at ih
      rw [ih]
      cases h : z.1.uses e <;> simp [charge,h]

private theorem transport (owner : Fin H.nE → Option (Fin G.nE))
    (budget : ∀ f e, owner f = some e → c e ≤ d f)
    (reach : ∀ p : Route G, Reach H.edge (fun f => ∃ e, owner f = some e ∧ p.uses e)
      (H.terminal p.src) (H.terminal p.dst)) (F : Stock G) (feas : Feasible G c F) :
    ∃ J : Stock H, Feasible H d J ∧ value F ≤ value J ∧ ∀ k, OnGrid k F → OnGrid k J := by
  choose packet reward hits using fun p => packet_of_reach owner p (reach p)
  refine ⟨packetStock F packet,⟨?_,?_⟩,?_,fun _ => packetStock_grid F packet⟩
  · intro w hw
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact feas.1 z hz
  · intro f
    apply (load_packetStock F packet feas.1 f).trans
    apply (total_mono F feas.1 _ (fun p => (charge p (owner f) : ℝ)) ?_).trans
    · rw [total_charge]
      cases ho : owner f with
      | none => simp
      | some e => exact (feas.2 e).trans (by exact_mod_cast budget f e ho)
    · intro z _ _
      dsimp only
      exact_mod_cast hits z.1 f
  · rw [value_packetStock]
    apply total_mono F feas.1 (fun p => (dist p.src p.dst : ℝ)) _
    intro z _ _
    dsimp only
    exact_mod_cast reward z.1

theorem Wiring.lift_stock (D : Wiring G H c d) (F : Stock G) (hf : Feasible G c F) :
    ∃ J : Stock H, Feasible H d J ∧ value F ≤ value J ∧ ∀ k, OnGrid k F → OnGrid k J :=
  transport D.owner D.owner_cap (lift_reach D) F hf

theorem Wiring.project_stock (D : Wiring G H c d) (J : Stock H) (hJ : Feasible H d J) :
    ∃ F : Stock G, Feasible G c F ∧ value J ≤ value F ∧ ∀ k, OnGrid k J → OnGrid k F := by
  have back (p : Route H) : Reach G.edge
      (fun e => ∃ f, some (D.external e) = some f ∧ p.uses f)
      (G.terminal p.src) (G.terminal p.dst) := by
    rw [← D.pin p.src,← D.pin p.dst]
    apply (down_reach D p.walksTo).mono
    intro e he
    exact ⟨_,rfl,List.contains_iff_mem.mpr he⟩
  have budget (e f) (eq : some (D.external e) = some f) : d f ≤ c e := by
    cases Option.some.inj eq
    exact (D.external_cap e).le
  exact transport _ budget back J hJ

theorem Wiring.gridOpt (D : Wiring G H c d) {k : ℕ} (opt : GridOpt H d k) : GridOpt G c k := by
  obtain ⟨J,hJ,grid⟩ := opt
  obtain ⟨F,feas,gain,hgrid⟩ := D.project_stock J hJ.1
  refine ⟨F,⟨feas,?_⟩,hgrid _ grid⟩
  intro F' hf
  obtain ⟨J',hj,up,_⟩ := D.lift_stock F' hf
  exact up.trans ((hJ.2 J' hj).trans gain)

end Multiflow.DoubleClique.FourValent

