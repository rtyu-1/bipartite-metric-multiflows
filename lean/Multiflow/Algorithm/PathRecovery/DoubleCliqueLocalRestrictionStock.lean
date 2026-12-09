import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestriction
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
import Multiflow.Existence.Splitting.DoubleCliqueUnitPacket
import Multiflow.Results.Fractionality.DoubleCliqueScaling

/-! Project real path weights to the actual doubled island. A sleeve may
select its copy by commodity color. Every other physical edge can carry
the two projections in separate copies. -/
namespace Multiflow.DoubleClique.CutParity.Restriction

open Sewing

variable {n m p q : ℕ} {G : Network n m}
variable (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U)
variable (label : Fin G.nE → Bool → Terminal p q)

noncomputable def visitReward (choose : Fin G.nE → Bool) (r : Route G) : ℕ :=
  ((routesVisits U ordinary r).map fun v =>
    dist (label v.enter (choose v.enter)) (label v.leave (choose v.leave))).sum

private theorem count_copy (choose : Fin G.nE → Bool) (r : Route G) (e : Fin G.nE) (b : Bool) :
    (((r.steps.filter fun z => visible G U z.1).map fun x =>
      copyEdge (G := G) x.1 (choose x.1)).count (copyEdge (G := G) e b)) ≤
      if visible G U e = true ∧ r.uses e = true ∧ choose e = b then 1 else 0 := by
  let f := fun i : Fin G.nE => copyEdge (G := G) i (choose i)
  have inj : Function.Injective f := fun i j h =>
    congrArg Prod.fst ((copyNumber G).injective h)
  let xs := (r.steps.filter fun z => visible G U z.1).map Prod.fst
  have sub : xs.Sublist (r.steps.map Prod.fst) := List.filter_sublist.map _
  have nd := ((edges_nodup _ r.walksTo r.simple).sublist sub).map inj
  change ((r.steps.filter _).map (f ∘ Prod.fst)).count _ ≤ _
  rw [← List.map_map]
  change (xs.map f).count _ ≤ _
  by_cases hm : copyEdge (G := G) e b ∈ xs.map f
  · rw [List.nodup_iff_count_eq_one.mp nd _ hm]
    obtain ⟨i,hi,h⟩ := List.mem_map.mp hm
    have eq : (i,choose i) = (e,b) := (copyNumber G).injective h
    obtain rfl : i = e := congrArg Prod.fst eq
    obtain ⟨z,hz,ze⟩ := List.mem_map.mp hi
    obtain ⟨inPath,vis⟩ := List.mem_filter.mp hz
    have used : r.uses i = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨z,inPath,ze⟩)
    have ok : visible G U i = true ∧ r.uses i = true ∧ choose i = b :=
      ⟨ze ▸ vis,used,congrArg Prod.snd eq⟩
    rw [if_pos ok]
  · rw [List.count_eq_zero.mpr hm]
    exact Nat.zero_le _

noncomputable def weightedReward (F : Stock G) (price : Route G → ℕ) : ℝ :=
  (F.map fun z => (price z.1 : ℝ) * z.2).sum

set_option maxHeartbeats 800000 in
/-- Select one copy of each physical edge separately on every original
route. A selected local copy carries at most its selected original load. -/
theorem project_stock (which : Route G → Fin G.nE → Bool) (F : Stock G)
    (nn : ∀ z ∈ F, 0 ≤ z.2) :
    ∃ H : Stock (localNetwork G U label), (∀ z ∈ H, 0 ≤ z.2) ∧
      (∀ e b, load H (copyEdge (G := G) e b) ≤
        if visible G U e then Island.tagColorLoad F e (fun r => which r e) b else 0) ∧
      weightedReward F (fun r => visitReward U ordinary label (which r) r) ≤ value H := by
  induction F with
  | nil =>
    refine ⟨[],by simp,?_,le_rfl⟩
    intro e b
    split <;> exact le_rfl
  | cons z F ih =>
    obtain ⟨H,hn,cap,gain⟩ := ih (fun a ha => nn a (.tail _ ha))
    obtain ⟨R,sub,score⟩ := project_route U ordinary label (which z.1) z.1
    let P := scale z.2 (unitStock 1 R)
    have hz := nn z List.mem_cons_self
    refine ⟨P ++ H,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
        simpa using hz
      · exact hn w h
    · intro e b
      have qbound := (sub.count_le (copyEdge (G := G) e b)).trans (count_copy U (which z.1) z.1 e b)
      have mass := unitStock_load 1 R (copyEdge (G := G) e b)
      simp only [Nat.cast_one,div_one] at mass
      have est := mul_le_mul_of_nonneg_left
        (mass.trans ((Nat.cast_le (α := ℝ)).mpr qbound)) hz
      have app : load (P++H) (copyEdge (G := G) e b) =
          load P (copyEdge (G := G) e b) + load H (copyEdge (G := G) e b) := by simp [load]
      rw [app,show load P _ = _ from load_scale z.2 (unitStock 1 R) _]
      apply (add_le_add est (cap e b)).trans
      change _ ≤ if visible G U e then
        (if z.1.uses e = true ∧ which z.1 e = b then 1 else 0) * z.2 +
          Island.tagColorLoad F e (fun r => which r e) b else 0
      cases hvis : visible G U e <;> cases hu : z.1.uses e <;> by_cases hc : which z.1 e = b <;>
        simp [hvis,hu,hc]
    · have app : value (P++H) = value P + value H := by simp [value]
      rw [app,show value P = _ from value_scale z.2 (unitStock 1 R),unitStock_value,
        Nat.cast_one,div_one]
      rw [mul_comm z.2]
      simpa only [weightedReward,List.map_cons,List.sum_cons,visitReward,routeReward] using
        add_le_add (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr score) hz) gain

def assignment (sleeve : Fin G.nE → Bool) (color : Route G → Bool) (b : Bool) (r : Route G)
    (e : Fin G.nE) : Bool := if sleeve e then color r else b

theorem tagColorLoad_not (F : Stock G) (e : Fin G.nE) (color : Route G → Bool) (b : Bool) :
    Island.tagColorLoad F e (fun r => !(color r)) b = Island.tagColorLoad F e color (!b) := by
  unfold Island.tagColorLoad
  congr 1
  funext r
  cases b <;> cases h : color r <;> simp [h]

theorem const_color_load (F : Stock G) (e : Fin G.nE) (b d : Bool) :
    Island.tagColorLoad F e (fun _ => d) b = if d = b then load F e else 0 := by
  induction F with
  | nil => split <;> rfl
  | cons z F ih =>
    change (if z.1.uses e = true ∧ d = b then 1 else 0) * z.2 +
      Island.tagColorLoad F e (fun _ => d) b = _
    rw [ih]
    by_cases eq : d = b <;> cases hu : z.1.uses e <;> simp [eq,hu,load]

theorem doubled_stock (sleeve : Fin G.nE → Bool) (color : Route G → Bool)
    (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2) :
    ∃ H : Stock (localNetwork G U label), (∀ z ∈ H, 0 ≤ z.2) ∧
      (∀ e b, load H (copyEdge (G := G) e b) ≤ if visible G U e then
        (if sleeve e then 2 * Island.tagColorLoad F e color b else load F e) else 0) ∧
      weightedReward F (fun r => visitReward U ordinary label (assignment sleeve color false r) r) +
        weightedReward F (fun r => visitReward U ordinary label (assignment sleeve color true r) r)
        ≤ value H := by
  obtain ⟨P,pn,pc,pg⟩ := project_stock U ordinary label (assignment sleeve color false) F nn
  obtain ⟨Q,qn,qc,qg⟩ := project_stock U ordinary label (assignment sleeve color true) F nn
  refine ⟨P++Q,fun z hz => (List.mem_append.mp hz).elim (pn z) (qn z),?_,?_⟩
  · intro e b
    have mass := add_le_add (pc e b) (qc e b)
    have app (k : Fin (localNetwork G U label).nE) :
        load (P++Q) k = load P k + load Q k := by simp [load]
    rw [app]
    apply mass.trans
    cases hv : visible G U e <;> cases hs : sleeve e <;>
      simp only [hv,hs,assignment,Bool.false_eq_true,if_false,if_true,zero_add,le_refl]
    · rw [const_color_load,const_color_load]
      cases b <;> simp
    · rw [two_mul]
  · simpa [value] using add_le_add pg qg

/-- Balanced sleeve loads make the projection feasible. On every unsplit
visible edge, strict slack of the original stock survives on both copies. -/
theorem feasible_doubled_stock (sleeve : Fin G.nE → Bool) (color : Route G → Bool)
    (c : Fin G.nE → ℕ) (F : Stock G) (hf : Feasible G c F)
    (balanced : ∀ e, visible G U e = true → sleeve e = true → ∀ b,
      2 * Island.tagColorLoad F e color b ≤ (c e : ℝ)) :
    ∃ H : Stock (localNetwork G U label), Feasible _ (localCap G c U label) H ∧
      (∀ e, visible G U e = true → sleeve e = false → ∀ b,
        load H (copyEdge (G := G) e b) ≤ load F e) ∧
      weightedReward F (fun r => visitReward U ordinary label (assignment sleeve color false r) r) +
        weightedReward F (fun r => visitReward U ordinary label (assignment sleeve color true r) r)
        ≤ value H := by
  obtain ⟨H,nn,cap,gain⟩ := doubled_stock U ordinary label sleeve color F hf.1
  refine ⟨H,⟨nn,?_⟩,?_,gain⟩
  · intro k
    obtain ⟨⟨e,b⟩,rfl⟩ := (copyNumber G).surjective k
    apply (cap e b).trans
    simp only [localCap,Equiv.symm_apply_apply]
    by_cases hv : (G.edge e).1 ∈ U ∨ (G.edge e).2 ∈ U
    · have vis : visible G U e = true := decide_eq_true hv
      simp only [vis,hv,if_true]
      split
      · rename_i hs
        exact balanced e vis hs b
      · exact hf.2 e
    · simp [visible,hv]
  · intro e hv hs b
    simpa [hv,hs] using cap e b

end Multiflow.DoubleClique.CutParity.Restriction
