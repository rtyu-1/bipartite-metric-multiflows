import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! Reduction of a line metric to ordinary single-commodity transshipment.
Fix an arbitrary reference orientation of the physical edges. A signed edge
flow is conserved off the terminals and lies between -capacity and capacity.
The two conventional inputs below are integer optimality of this arc LP
and decomposition of an integer flow into terminal paths and cycles. -/
namespace Multiflow.DoubleClique.LineFlow

variable {n m : ℕ} {G : Network n m}
abbrev V (G : Network n m) := Fin G.nV
abbrev E (G : Network n m) := Fin G.nE

private noncomputable def dot (a x : E G → ℝ) := ∑ e, a e * x e

/-- Oriented potential difference on each physical edge. -/
def gradient (G : Network n m) (p : V G → ℝ) (e : E G) :=
  p (G.edge e).2 - p (G.edge e).1

/-- Testing against the vertex indicator gives signed inflow minus outflow. -/
def Conserved (G : Network n m) (x : E G → ℝ) : Prop :=
  ∀ v, (∀ t, v ≠ G.terminal t) →
    dot (gradient G (fun u => if u = v then 1 else 0)) x = 0

def ArcFeasible (G : Network n m) (c : E G → ℕ) (x : E G → ℝ) : Prop :=
  Conserved G x ∧ ∀ e, |x e| ≤ c e

/-- Integral optimum for a bounded single-commodity transshipment with
arbitrary linear arc profits; the zero edge flow is always feasible. -/
def IntegralTransshipment : Prop :=
  ∀ {n m} (G : Network n m) (c : E G → ℕ) (a : E G → ℝ),
    ∃ j : E G → ℤ, ArcFeasible G c (fun e => (j e : ℝ)) ∧
      ∀ x, ArcFeasible G c x → dot a x ≤ dot a (fun e => (j e : ℝ))

private def realStock (L : List (Route G × ℕ)) : Stock G :=
  L.map fun a => (a.1,(a.2:ℝ))

private noncomputable def endpointSum (p : V G → ℝ) (F : Stock G) : ℝ :=
  (F.map fun a => (p (G.terminal a.1.dst) - p (G.terminal a.1.src)) * a.2).sum

/-- Ordinary integer flow decomposition in path form. Cycles contribute
zero to every potential difference. Splitting paths at terminals preserves
all vertex imbalances and gives the proper paths used by `Route`. -/
def IntegralDecomposition : Prop :=
  ∀ {n m} (G : Network n m) (j : E G → ℤ), Conserved G (fun e => (j e : ℝ)) →
    ∃ L : List (Route G × ℕ),
      (∀ e, load (realStock L) e ≤ |(j e : ℝ)|) ∧
      ∀ p : V G → ℝ, dot (gradient G p) (fun e => (j e : ℝ)) = endpointSum p (realStock L)

private theorem edge_vertices {u v : V G} {l : List (E G × V G)}
    (h : G.WalksTo u l v) {e : E G} (hm : e ∈ l.map Prod.fst) :
    (G.edge e).1 ∈ u :: l.map Prod.snd ∧ (G.edge e).2 ∈ u :: l.map Prod.snd := by
  induction l generalizing u with
  | nil => simp at hm
  | cons a l ih =>
    rcases a with ⟨f,w⟩
    rcases h with ⟨hj,ht⟩
    rcases List.mem_cons.mp hm with eq | hm
    · subst e
      rcases hj with h | h <;> simp [h]
    · obtain ⟨h₁,h₂⟩ := ih ht hm
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

private theorem edges_nodup {u v : V G} {l : List (E G × V G)}
    (h : G.WalksTo u l v) (hs : (u :: l.map Prod.snd).Nodup) :
    (l.map Prod.fst).Nodup := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨e,w⟩
    rcases h with ⟨hj,ht⟩
    rcases List.nodup_cons.mp hs with ⟨hn,hs⟩
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht hs⟩
    intro hm
    obtain ⟨h₁,h₂⟩ := edge_vertices ht hm
    rcases hj with h | h
    · exact hn (by simpa [h] using h₁)
    · exact hn (by simpa [h] using h₂)

private noncomputable def direction (G : Network n m) (e : E G) (w : V G) : ℝ :=
  if w = (G.edge e).2 then 1 else -1

private noncomputable def signal (G : Network n m) : List (E G × V G) → E G → ℝ
  | [], _ => 0
  | (f,w)::l, e => (if e = f then direction G f w else 0) + signal G l e

private theorem signal_zero (l : List (E G × V G)) (e : E G)
    (hm : e ∉ l.map Prod.fst) : signal G l e = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨f,w⟩
    simp only [List.map_cons,List.mem_cons,not_or] at hm
    simp [signal,hm.1,ih hm.2]

private theorem abs_signal (l : List (E G × V G)) (h : (l.map Prod.fst).Nodup) (e : E G) :
    |signal G l e| = if e ∈ l.map Prod.fst then 1 else 0 := by
  induction l with
  | nil => simp [signal]
  | cons a l ih =>
    rcases a with ⟨f,w⟩
    rcases List.nodup_cons.mp h with ⟨hn,hrest⟩
    by_cases he : e = f
    · subst e
      simp only [signal,if_true,signal_zero l f hn,add_zero,List.map_cons,List.mem_cons,
        true_or,direction]
      split <;> norm_num
    · simp [signal,he,ih hrest]

private theorem telescope {u v : V G} {l : List (E G × V G)}
    (h : G.WalksTo u l v) (p : V G → ℝ) :
    dot (gradient G p) (signal G l) = p v - p u := by
  induction l generalizing u with
  | nil =>
    change u = v at h
    simp [dot,signal,h]
  | cons a l ih =>
    rcases a with ⟨e,w⟩
    rcases h with ⟨hj,ht⟩
    have next := ih ht
    unfold dot at next ⊢
    simp only [signal,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,next]
    rcases hj with h | h
    · simp [direction,gradient,h]
    · by_cases eq : w = u <;> simp [direction,gradient,h,eq]

private noncomputable def uphill (p : V G → ℝ) (r : Route G) : ℝ :=
  if p (G.terminal r.src) ≤ p (G.terminal r.dst) then 1 else -1

private noncomputable def toArcs (p : V G → ℝ) : Stock G → E G → ℝ
  | [], _ => 0
  | (r,w)::F,e => signal G r.steps e * (uphill p r * w) + toArcs p F e

private theorem dot_cons (p q : V G → ℝ) (r : Route G) (w : ℝ) (F : Stock G) :
    dot (gradient G q) (toArcs p ((r,w)::F)) =
      (q (G.terminal r.dst) - q (G.terminal r.src)) * (uphill p r * w) +
        dot (gradient G q) (toArcs p F) := by
  unfold dot
  simp only [toArcs,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  rw [show (∑ e, gradient G q e * signal G r.steps e) = _ from telescope r.walksTo q]

private theorem arcs_feasible (p : V G → ℝ) (F : Stock G) {c : E G → ℕ}
    (h : Feasible G c F) : ArcFeasible G c (toArcs p F) := by
  constructor
  · intro v hv
    let q : V G → ℝ := fun u => if u = v then 1 else 0
    change dot (gradient G q) (toArcs p F) = 0
    clear h
    induction F with
    | nil => simp [dot,toArcs]
    | cons a F ih =>
      rcases a with ⟨r,w⟩
      rw [dot_cons,ih]
      simp [q,(hv r.src).symm,(hv r.dst).symm]
  · intro e
    refine le_trans ?_ (h.2 e)
    have nn := h.1
    clear h
    induction F with
    | nil => simp [toArcs,load]
    | cons a F ih =>
      rcases a with ⟨r,w⟩
      have hw : 0 ≤ w := nn (r,w) (by simp)
      have old := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
      change |signal G r.steps e * (uphill p r * w) + toArcs p F e| ≤
        (if r.uses e then w else 0) + load F e
      apply (abs_add_le ..).trans
      apply add_le_add _ old
      rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_signal _ (edges_nodup r.walksTo r.simple)]
      have hu : |uphill p r| = 1 := by unfold uphill; split <;> norm_num
      rw [hu,one_mul]
      by_cases he : e ∈ r.steps.map Prod.fst <;> simp [Route.uses,he]

def MetricPotential (G : Network n m) (p : V G → ℝ) : Prop :=
  ∀ s t, (dist s t : ℝ) = |p (G.terminal t) - p (G.terminal s)|

private theorem arcs_value (p : V G → ℝ) (h : MetricPotential G p) (F : Stock G) :
    dot (gradient G p) (toArcs p F) = value F := by
  induction F with
  | nil => simp [dot,toArcs,value]
  | cons a F ih =>
    rcases a with ⟨r,w⟩
    change _ = (dist r.src r.dst : ℝ) * w + value F
    rw [dot_cons,ih,h]
    unfold uphill
    split
    · rename_i he
      rw [abs_of_nonneg (sub_nonneg.mpr he),one_mul]
    · rename_i he
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge he))]
      ring

private theorem integer_stock (L : List (Route G × ℕ)) :
    (∀ a ∈ realStock L, 0 ≤ a.2) ∧ OnGrid 1 (realStock L) := by
  constructor
  · intro a ha
    obtain ⟨⟨r,z⟩,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.cast_nonneg _
  · intro a ha
    obtain ⟨⟨r,z⟩,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨z,by simp⟩

private theorem endpoint_le (p : V G → ℝ) (h : MetricPotential G p)
    (F : Stock G) (nn : ∀ a ∈ F, 0 ≤ a.2) : endpointSum p F ≤ value F := by
  induction F with
  | nil => simp [endpointSum,value]
  | cons a F ih =>
    rcases a with ⟨r,w⟩
    have hw : 0 ≤ w := nn (r,w) (by simp)
    change _ + endpointSum p F ≤ (dist r.src r.dst : ℝ) * w + value F
    rw [h]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hw)
      (ih (fun b hb => nn b (List.mem_cons_of_mem _ hb)))

/-- A line metric is solved by a single ordinary transshipment LP. -/
theorem integral_of_potential (opt : IntegralTransshipment) (decomp : IntegralDecomposition)
    (p : V G → ℝ) (metric : MetricPotential G p) (c : E G → ℕ) : GridOpt G c 1 := by
  obtain ⟨j,hj,best⟩ := opt G c (gradient G p)
  obtain ⟨L,loads,balances⟩ := decomp G j hj.1
  obtain ⟨nn,grid⟩ := integer_stock L
  refine ⟨realStock L, ⟨⟨nn,fun e => (loads e).trans (hj.2 e)⟩,?_⟩,grid⟩
  intro F hF
  calc
    value F = dot (gradient G p) (toArcs p F) := (arcs_value p metric F).symm
    _ ≤ dot (gradient G p) (fun e => (j e : ℝ)) := best _ (arcs_feasible p F hF)
    _ = endpointSum p (realStock L) := balances p
    _ ≤ value (realStock L) := endpoint_le p metric _ nn

private noncomputable def place (G : Network n m) (s : Terminal n m → ℝ) (v : V G) : ℝ := by
  classical
  exact if h : ∃ t, G.terminal t = v then s (Classical.choose h) else 0

private theorem place_terminal (s : Terminal n m → ℝ) (t : Terminal n m) :
    place G s (G.terminal t) = s t := by
  classical
  unfold place
  have hex : ∃ u, G.terminal u = G.terminal t := ⟨t,rfl⟩
  rw [dif_pos hex]
  exact congrArg s (G.terminal_injective (Classical.choose_spec hex))

private def score : Terminal 1 2 → ℕ
  | .inl _ => 1
  | .inr i => if i.val = 0 then 0 else 2

private def binary : Terminal 1 1 → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem one_one (opt : IntegralTransshipment) (decomp : IntegralDecomposition) :
    GeneralBound 1 1 1 := by
  intro G c
  apply integral_of_potential opt decomp (place G (fun t => (binary t:ℝ))) _ c
  intro s t
  simp only [place_terminal]
  have tab : ∀ a b : Terminal 1 1,
    (dist a b : ℤ) = |(binary b : ℤ) - (binary a : ℤ)| := by decide
  exact_mod_cast tab s t

theorem one_two (opt : IntegralTransshipment) (decomp : IntegralDecomposition) :
    GeneralBound 1 2 1 := by
  intro G c
  apply integral_of_potential opt decomp (place G (fun t => (score t:ℝ))) _ c
  intro s t
  simp only [place_terminal]
  have tab : ∀ a b : Terminal 1 2,
    (dist a b : ℤ) = |(score b : ℤ) - (score a : ℤ)| := by decide
  exact_mod_cast tab s t

/-- Specialize transshipment optimality to the one three-terminal potential
that is used by the line metric. -/
theorem one_two_of_optimal_arcs
    (get : ∀ (G : Network 1 2) (c : E G → ℕ) (p : V G → ℝ),
      p (G.terminal (.inr 0)) = 0 → p (G.terminal (.inr 1)) = 2 →
      p (G.terminal (.inl 0)) = 1 →
      ∃ j : E G → ℤ, ArcFeasible G c (fun e => (j e : ℝ)) ∧
        ∀ x, ArcFeasible G c x →
          (∑ e, gradient G p e * x e) ≤ ∑ e, gradient G p e * (j e : ℝ))
    (decomp : IntegralDecomposition) : GeneralBound 1 2 1 := by
  intro G c
  let p := place G (fun t => (score t : ℝ))
  have metric : MetricPotential G p := by
    intro s t
    simp only [p,place_terminal]
    have tab : ∀ a b : Terminal 1 2,
        (dist a b : ℤ) = |(score b : ℤ) - (score a : ℤ)| := by decide
    exact_mod_cast tab s t
  obtain ⟨j,hj,best⟩ := get G c p (by simp [p,place_terminal,score])
    (by simp [p,place_terminal,score]) (by simp [p,place_terminal,score])
  obtain ⟨L,loads,balances⟩ := decomp G j hj.1
  obtain ⟨nn,grid⟩ := integer_stock L
  refine ⟨realStock L, ⟨⟨nn,fun e => (loads e).trans (hj.2 e)⟩,?_⟩,grid⟩
  intro F hF
  calc
    value F = dot (gradient G p) (toArcs p F) := (arcs_value p metric F).symm
    _ ≤ dot (gradient G p) (fun e => (j e : ℝ)) := best _ (arcs_feasible p F hF)
    _ = endpointSum p (realStock L) := balances p
    _ ≤ value (realStock L) := endpoint_le p metric _ nn

end Multiflow.DoubleClique.LineFlow
