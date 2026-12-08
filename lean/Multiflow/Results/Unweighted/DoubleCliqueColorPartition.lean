import Multiflow.Existence.InternalEdges.DoubleCliqueNeutralRounding
import Multiflow.Results.Fractionality.DoubleCliqueScaling
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport

/-! Round the two colors separately when a real saturated stock fits an
integer partition of the physical edges. Doubling makes each restricted
network inner Eulerian, including shores with an odd boundary vertex. -/
namespace Multiflow.DoubleClique.Pooling
open Island
noncomputable section
open scoped Classical
variable {n m p q : ℕ} {G : Network n m}

def bank (F : Stock G) (b : Bool) : Stock G :=
  F.filter (fun a => terminalBlue a.1.src == b)

private theorem split_value (F : Stock G) : value (bank F false) + value (bank F true) = value F := by
  induction F with
  | nil => simp [bank,value]
  | cons a F ih =>
    cases h : terminalBlue a.1.src <;> simp [bank,value,h] at ih ⊢ <;> linarith

private def redTag : Terminal n m → Terminal 2 n
  | .inl i => .inr i
  | .inr _ => .inl 0

private def blueTag : Terminal n m → Terminal 2 m
  | .inl _ => .inl 0
  | .inr i => .inr i

private theorem red_metric (s t : Terminal n m) (ne : redTag s ≠ redTag t) :
    dist (redTag s) (redTag t) = dist s t := by
  cases s <;> cases t <;> simp_all [redTag,dist]

private theorem blue_metric (s t : Terminal n m) (ne : blueTag s ≠ blueTag t) :
    dist (blueTag s) (blueTag t) = dist s t := by
  cases s <;> cases t <;> simp_all [blueTag,dist]

private theorem recover_grid (tag : Terminal n m → Terminal 2 q)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (small : EulerBound 2 q 1) (d : Fin G.nE → ℕ) (F : Stock G) (valid : Feasible G d F)
    (good : ∀ a ∈ F, 0 < a.2 → tag a.1.src ≠ tag a.1.dst) :
    ∃ H : Stock G, Feasible G d H ∧ value F ≤ value H ∧ OnGrid 2 H := by
  obtain ⟨L,nn,bud,score⟩ := project_stock tag F valid.1
    (fun a ha pos => ⟨good a ha pos,metric _ _ (good a ha pos)⟩)
  obtain ⟨R,opt,g⟩ := generalBound_of_eulerBound small (network G tag) d
  obtain ⟨H,lift⟩ := lift_stock tag metric R
  obtain ⟨hn,hc,hv,hg⟩ := lift opt.1.1
  refine ⟨H,⟨hn,fun e => (hc e).le.trans (opt.1.2 e)⟩,?_,hg 2 g⟩
  rw [hv,← score]
  exact opt.2 L ⟨nn,fun e => (bud e).trans (valid.2 e)⟩

theorem half_of_color_partition (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (c : Fin G.nE → ℕ) (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F)
    (mask : Fin G.nE → Bool)
    (bud : ∀ b e, load (bank F b) e ≤ if mask e = b then (c e : ℝ) else 0) :
    GridOpt G c 2 := by
  let d (b : Bool) (e : Fin G.nE) := if mask e = b then c e else 0
  have validBank (b : Bool) : Feasible G (d b) (bank F b) := by
    refine ⟨fun a ha => valid.1 a (List.mem_filter.mp ha).1,fun e => ?_⟩
    by_cases h : mask e = b <;> simpa [d,h] using bud b e
  have info (b : Bool) (a) (ha : a ∈ bank F b) (pos : 0 < a.2) :
      terminalBlue a.1.src = b ∧ dist a.1.src a.1.dst = 2 := by
    have hh := List.mem_filter.mp ha
    exact ⟨beq_iff_eq.mp hh.2,sat.2 a hh.1 pos⟩
  obtain ⟨R,rv,rs,rg⟩ := recover_grid redTag red_metric blue (d false) (bank F false) (validBank false) (by
    intro a ha pos
    obtain ⟨hh,score⟩ := info false a ha pos
    cases hs : a.1.src <;> cases ht : a.1.dst <;>
      simp_all [redTag,terminalBlue,dist])
  obtain ⟨T,tv,ts,tg⟩ := recover_grid blueTag blue_metric red (d true) (bank F true) (validBank true) (by
    intro a ha pos
    obtain ⟨hh,score⟩ := info true a ha pos
    cases hs : a.1.src <;> cases ht : a.1.dst <;>
      simp_all [blueTag,terminalBlue,dist])
  have all : Feasible G c (R ++ T) := by
    refine ⟨fun a ha => (List.mem_append.mp ha).elim (rv.1 _) (tv.1 _),fun e => ?_⟩
    have h := add_le_add (rv.2 e) (tv.2 e)
    cases he : mask e <;> simpa [d,he,load] using h
  have high : value F ≤ value (R ++ T) := by
    rw [← split_value F]
    simpa [value] using add_le_add rs ts
  refine ⟨R ++ T,⟨all,fun H hH => (value_le_ceiling hH).trans ?_⟩,?_⟩
  · exact ((ceiling_iff_saturated valid).mpr sat).symm.le.trans high
  · intro a ha
    exact (List.mem_append.mp ha).elim (rg _) (tg _)

end
end Multiflow.DoubleClique.Pooling
