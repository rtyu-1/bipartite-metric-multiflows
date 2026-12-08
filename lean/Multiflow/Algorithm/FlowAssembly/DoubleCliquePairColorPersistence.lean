import Multiflow.Algorithm.PathRecovery.DoubleCliquePairRowsRead
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenColorCache

/-! Value-preserving pair splits preserve every frozen retained edge.
The center introduced by expanding a chord is ordinary, so erasing
one child route leaves its actual two terminals and their colors intact. -/
namespace Multiflow.DoubleClique.Island.FrozenColorCache
open PairRowsRead ForkValueScan GeneratorAssembly GeneratorChannels EdgePriceQuery CornerColorLedger
open private leg expand expand_walk expand_cost legCost from Multiflow.Algorithm.PathRecovery.DoubleCliquePairRowsRead
open private oriented preceding used_sum stock_bill cost_count from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
open private total total_mono load_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
variable {n m k r : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV} (P : ForkRows r G c v)
private abbrev Steps (G : Network n m) := List (Fin G.nE × Fin G.nV)

private theorem arrivals (f : Fin (graph P).nE) {u w : Fin G.nV}
    (hw : (graph P).Joins f u w) :
    ((oriented G (leg P f) w).map Prod.snd)=[w] ∨
    ((oriented G (leg P f) w).map Prod.snd)=[v,w] := by
  have run (a : Fin (G.nE+r)) (h : (graph P).Joins a u w) :
      ((oriented G (leg P a) w).map Prod.snd)=[w] ∨
      ((oriented G (leg P a) w).map Prod.snd)=[v,w] := by
    revert h
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · intro h
      left
      simp only [Network.Joins,graph,Fin.addCases_left] at h
      rcases h with h|h <;> simp [oriented,preceding,leg,Fin.addCases_left,h,eq_comm]
      split <;> simp_all
    · intro h
      right
      simp only [Network.Joins,graph,Fin.addCases_right] at h
      rcases h with h|h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;>
        simp [oriented,preceding,leg,Fin.addCases_right]
      split <;> simp_all [preceding]
  exact run f hw

private theorem verts {u t : Fin G.nV} (xs : Steps (graph P)) (hw : (graph P).WalksTo u xs t) :
    ∀ w∈((expand P xs).map Prod.snd).dropLast, w=v ∨ w∈(xs.map Prod.snd).dropLast := by
  induction xs generalizing u with
  | nil => simp [expand]
  | cons z zs ih =>
    have head := arrivals P z.1 hw.1
    change ∀ w∈((oriented G (leg P z.1) z.2++expand P zs).map Prod.snd).dropLast,_ 
    rw [List.map_append]
    cases zs with
    | nil => rcases head with h|h <;> simp [expand,h]
    | cons a as =>
      have tail := ih hw.2
      have nz : ((expand P (a::as)).map Prod.snd)≠[] := by
        change ((oriented G (leg P a.1) a.2++expand P as).map Prod.snd)≠[]
        rw [List.map_append]
        rcases arrivals P a.1 hw.2.1 with h|h <;> simp [h]
      rw [List.dropLast_append_of_ne_nil nz]
      intro w mem
      rcases List.mem_append.mp mem with early|late
      · change w=v ∨ w∈z.2::(List.map Prod.snd (a::as)).dropLast
        rcases head with h|h
        · rw [h,List.mem_singleton] at early
          exact Or.inr (List.mem_cons.mpr (.inl early))
        · simp [h] at early
          exact early.elim Or.inl (fun eq => Or.inr (List.mem_cons.mpr (.inl eq)))
      · rcases tail w late with eq|inside
        · exact Or.inl eq
        · right; exact List.mem_cons_of_mem _ inside

private def project (p : Route (graph P)) :=
  Sewing.lastExitRoute (G:=G) p.distinct (expand P p.steps) (expand_walk P p.walksTo)
    (fun w hw => ((verts P p.steps p.walksTo w hw).elim (fun eq => eq ▸ P.ordinary) (p.interior w)))

private theorem charge_bound (p : Route (graph P)) (j : Fin G.nE) :
    packetHits [(project P p).val] j ≤ ∑ f,if p.uses f then (leg P f).bill G j else 0 := by
  have A := ((project P p).property.2.2.map Prod.fst).count_le j
  have count : legCost j (expand P p.steps)=((expand P p.steps).map Prod.fst).count j := cost_count G _ j
  rw [←used_sum p,←expand_cost,count]
  simpa [packetHits] using A

private theorem remote (j : Fin G.nE) (kept : ForkRows.kept (v:=v) j) (p : Route (graph P))
    (uses : (project P p).val.uses j=true) : p.uses (j.castAdd r)=true := by
  have a := charge_bound P p j
  have pos : 0<packetHits [(project P p).val] j := by
    simpa [packetHits] using List.count_pos_iff.mpr (List.contains_iff_mem.mp uses)
  have no (i) : P.arm i≠j := by
    rintro rfl
    rcases P.joined i with h|h <;> simp [ForkRows.kept,h] at kept
  change _ ≤ ∑ f : Fin (G.nE+r),if p.uses f then (leg P f).bill G j else 0 at a
  rw [Fin.sum_univ_add] at a
  simp only [leg,Fin.addCases_left,Fin.addCases_right,Expansion.bill,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,no,if_false,zero_add,ite_self,Finset.sum_const_zero] at a
  by_contra h
  have all (e : Fin G.nE) :
      (if p.uses (e.castAdd r) then (if e=j then 1 else 0) else 0 : ℕ)=0 := by
    by_cases eq : e=j <;> simp_all
  simp [all] at a
  omega

private def packets (p : Route (graph P)) := [(project P p).val]

private theorem lifted_value (F : Stock (graph P)) : value (packetStock F (packets P))=value F := by
  induction F with
  | nil => rfl
  | cons z zs ih =>
    change ↑(dist (project P z.1).val.src (project P z.1).val.dst)*z.2+
      value (packetStock zs (packets P))=_
    rw [(project P z.1).property.1,(project P z.1).property.2.1,ih]
    rfl

private theorem lifted_fits (F : Stock (graph P)) (fit : Feasible _ (cap P) F) :
    Feasible G c (packetStock F (packets P)) := by
  refine ⟨?_,fun e => ?_⟩
  · intro a ha
    obtain ⟨z,hz,part⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp part
    exact fit.1 z hz
  · let b (f : Fin (graph P).nE) := (leg P f).bill G e
    apply (load_packetStock F (packets P) fit.1 e).trans
    apply (total_mono F fit.1 _ (fun p => ((∑ f, if p.uses f then b f else 0 : ℕ) : ℝ)) ?_).trans
    · rw [stock_bill]
      have lim (f : Fin (graph P).nE) :
          (b f:ℝ)*load F f≤(cap P f:ℝ)*b f := by
        rw [mul_comm (cap P f:ℝ)]
        exact mul_le_mul_of_nonneg_left (fit.2 f) (Nat.cast_nonneg _)
      exact (Finset.sum_le_sum (fun f _ => lim f)).trans (by exact_mod_cast leg_capacity P e)
    · intro z _ _
      exact Nat.cast_le.mpr (charge_bound P z.1 e)

private theorem colors (j : Fin G.nE) (kept : ForkRows.kept (v:=v) j) (F : Stock (graph P))
    (nn : ∀ z∈F,0≤z.2) (b : Bool) :
    traffic (packetStock F (packets P)) j (some b) ≤ traffic F (j.castAdd r) (some b) := by
  induction F with
  | nil => exact le_rfl
  | cons z zs ih =>
    have tail := ih (fun x h => nn x (.tail _ h))
    let p := z.1
    let q := (project P p).val
    have same : q.src=p.src := (project P p).property.1
    have per : (if q.uses j=true ∧ terminalBlue q.src=b then (1:ℝ) else 0) ≤
        (if p.uses (j.castAdd r)=true ∧ terminalBlue p.src=b then 1 else 0) := by
      rw [same]
      by_cases h : q.uses j=true
      · simp [h,remote P j kept p h]
      · simp [h]; split <;> norm_num
    exact add_le_add (mul_le_mul_of_nonneg_right per (nn z List.mem_cons_self)) tail

theorem after_pair (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (graph P) (cap P)=W G c)
    (j : Fin G.nE) (keep : ForkRows.kept (v:=v) j) (unit : c j≤1) (old : Frozen c j) :
    Frozen (G:=graph P) (cap P) (j.castAdd r) := by
  intro k hk F opt grid b
  let A := packetStock F (packets P)
  have valueEq := lifted_value P F
  have best : Optimal G c A := by
    refine ⟨lifted_fits P F opt.1,fun H hf => ?_⟩
    obtain ⟨g,_,eq⟩ := exactW G c
    have child := optimal_value W exactW (dual (graph P)) opt
    rw [same,eq,bill_cast] at child
    have weak := weakDuality (pinned_admissible g.val g.property) hf
    change value H ≤ pinnedCost c g at weak
    change value H ≤ value (packetStock F (packets P))
    linarith
  have gr := packetStock_grid F (packets P) grid
  have lo (s : Bool) : 1/2≤traffic F (j.castAdd r) (some s) :=
    (old k hk A best gr s).symm.le.trans (colors P j keep F opt.1.1 s)
  have high := opt.1.2 (j.castAdd r)
  simp only [cap,Fin.addCases_left,keep,if_true] at high
  have all := tagColorLoad_add F (j.castAdd r) (fun p => terminalBlue p.src)
  change traffic F (j.castAdd r) (some false)+traffic F (j.castAdd r) (some true)=_ at all
  have cap : (c j:ℝ)≤1 := by exact_mod_cast unit
  have yes := lo true
  have no := lo false
  cases b <;> linarith

end Multiflow.DoubleClique.Island.FrozenColorCache
