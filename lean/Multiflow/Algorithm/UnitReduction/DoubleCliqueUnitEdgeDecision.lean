import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
import Multiflow.Existence.Splitting.DoubleCliqueSleeveTags
import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery

/-! The pure-color tests of the positive unit-edge algorithm. The two corner
graphs share the same topology and differ only in their four replacement
capacities. A successful test gives a smaller grid problem; two failures
force half of each color in *every* optimum of the physical parent graph. -/
namespace Multiflow.DoubleClique.Island.UnitEdgeDecision

variable {n m : ℕ} {G : Network n m}

/-- Red is the `true` corner, while `terminalBlue` uses `false` for red. -/
def allowed (r : Bool) : Site n m → Site n m → Bool
  | .midpoint a b, .midpoint d k =>
    decide (dist (midpointOwner (!r) a b) (midpointOwner (!r) d k) = 2)
  | _, _ => true

theorem allowed_iff (r : Bool) (u v : Site n m) :
    allowed r u v = true ↔ TagColorAllowed (!r) u v := by
  cases u <;> cases v <;> simp [allowed,TagColorAllowed]

/-- The parent value is cached and all costs are in doubled units. -/
def test (u v : Site n m) (base : ℕ) (W : (Fin (G.nE+4) → ℕ) → ℕ)
    (c : Fin G.nE → ℕ) (e : Fin G.nE) (r : Bool) : Bool :=
  allowed r u v && decide (base + 4 ≤ W (cornerCapacity c e r))

/-- Try red first. The second value query is needed only if red fails. -/
def choose (pass : Bool → Bool) : Option Bool :=
  if pass true then some true else if pass false then some false else none

private theorem pass_of_choice {pass : Bool → Bool} {r : Bool} (h : choose pass = some r) :
    pass r = true := by
  cases hr : pass true <;> cases hb : pass false <;> cases r <;> simp_all [choose]

private theorem fail_of_none {pass : Bool → Bool} (h : choose pass = none) (r : Bool) :
    pass r = false := by
  cases hr : pass true <;> cases hb : pass false <;> cases r <;> simp_all [choose]

def Pass (c : Fin G.nE → ℕ) (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (f : Pinned G) (r : Bool) : Prop :=
  TagColorAllowed (!r) (f.val (G.edge e).1) (f.val (G.edge e).2) ∧
  Reaches (tagNetwork e red blue) (fun j => (cornerCapacity c e r j : ℝ)) (pinnedCost c f + 2)

private theorem scalar_reaches {H : Network n m} (d : Fin H.nE → ℕ)
    (W : (Fin H.nE → ℕ) → ℕ) (exactW : EdgePriceQuery.ExactValue H W)
    (dual : PinnedDuality H) (base : ℕ) (cost : ℝ) (baseEq : (base : ℝ) = 2 * cost) :
    base + 4 ≤ W d ↔ Reaches H (fun j => (d j : ℝ)) (cost + 2) := by
  obtain ⟨g,hg,score⟩ := exactW d
  obtain ⟨_,_,S,opt,_,_⟩ := all_minimizers_price d dual
  have tight := tight_at_minimizer d dual opt hg
  have eqn : (W d : ℝ) = 2 * value S := by rw [score,EdgePriceQuery.bill_cast,tight]
  constructor
  · intro good
    have le : (base : ℝ) + 4 ≤ (W d : ℝ) := by exact_mod_cast good
    exact ⟨S,opt.1.1,opt.1.2,by linarith⟩
  · rintro ⟨F,nn,cap,ge⟩
    have le := opt.2 F ⟨nn,cap⟩
    have bound : (base : ℝ) + 4 ≤ (W d : ℝ) := by linarith
    exact_mod_cast bound

/-- An exact scalar value oracle on the tagged topology implements the test. -/
theorem test_correct (c : Fin G.nE → ℕ) (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (f : Pinned G) (W : (Fin (G.nE+4) → ℕ) → ℕ)
    (exactW : EdgePriceQuery.ExactValue (tagNetwork e red blue) W)
    (dual : PinnedDuality (tagNetwork e red blue)) (r : Bool) :
    test (G := G) (f.val (G.edge e).1) (f.val (G.edge e).2) (EdgePriceQuery.bill c f) W c e r = true
      ↔ Pass c e red blue f r := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,allowed_iff,Pass]
  exact and_congr_right (fun _ => scalar_reaches (H := tagNetwork e red blue)
    (cornerCapacity c e r) W exactW dual _ _ (EdgePriceQuery.bill_cast c f))

/-- A reported pure color restores every grid child optimum, including when
a previously chosen parent optimum has zero traffic of that color. -/
theorem lift_pass (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G)
    (priced : 0 < lengthOf (G := G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (ok : Pass c e red blue f r) {k : ℕ} (hk : 0 < k)
    (child : GridOpt (tagNetwork e red blue) (cornerCapacity c e r) k) : GridOpt G c k := by
  obtain ⟨allow,F,nn,cap,ge⟩ := ok
  obtain ⟨S,best,grid⟩ := child
  have offset := TagRewards.bankShape_offset c e unit red blue f banks (if r then 1 else 0)
  have expensive := active_tags_expensive c e unit red blue r f priced offset
  rw [taggedPrice_corner] at offset
  have bound := weakDuality
    (pinned_admissible (tagPin e red blue f).val (tagPin e red blue f).property) best.1
  change value S ≤ pinnedCost (cornerCapacity c e r) (tagPin e red blue f) at bound
  have gain : value S = pinnedCost c f + 2 :=
    (bound.trans_eq offset).antisymm (ge.trans (best.2 F ⟨nn,cap⟩))
  exact CornerPackets.gridOpt_of_allowed_corner_stock hk c e unit f red blue r banks
    allow expensive S best.1 grid gain (gain.trans offset.symm)

/-- If neither legal pure corner reaches the target, the actual two color
loads are both one half. No induction hypothesis or counterexample
assumption is needed. -/
theorem half_of_failed_tests (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1) (eu : InnerEuler G c)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G) (hf : f ∈ minimizers G c)
    (priced : 0 < lengthOf (G := G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (parentDual : PinnedDuality G) (childDual : PinnedDuality (tagNetwork e red blue))
    (fail : ∀ r, ¬ Pass c e red blue f r) (F : Stock G) (opt : Optimal G c F) :
    tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
    tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2 := by
  let color : Route G → Bool := fun p => terminalBlue p.src
  let x := tagColorLoad F e color false
  have tight := tight_at_minimizer c parentDual opt hf
  have full := full_of_positive_price (pinned_admissible f.val f.property) opt.1 tight priced
  have transport := reaches_tagged_at_bank c e unit red blue F opt.1 full f tight banks
  have lo := tagColorLoad_nonneg F opt.1.1 e color false
  have nonnegBlue := tagColorLoad_nonneg F opt.1.1 e color true
  have total := tagColorLoad_add F e color
  rw [full,unit,Nat.cast_one] at total
  obtain ⟨v,hv⟩ := pinnedCost_integer_of_euler c eu f
  have target : value F + 2 = ((v + 2 : ℕ) : ℝ) := by rw [tight,hv]; norm_num
  rw [target] at transport
  have rounded := majority_tag_capacity c e unit eu red blue childDual (v+2) (x := x)
    lo (by dsimp [x]; linarith) transport
  have impossible (r : Bool) (traffic : 0 < tagColorLoad F e color (!r))
      (reach : Reaches (tagNetwork e red blue) (tagCapacity c e (if r then 1 else 0))
        ((v+2 : ℕ) : ℝ)) : False := by
    apply fail r
    refine ⟨tagColorAllowed_of_traffic c F opt.1 e f tight banks (!r) traffic,?_⟩
    simpa only [corner_cast,← target,tight] using reach
  have half : x = 1/2 := by
    rcases lt_trichotomy x (1/2) with smaller | eq | larger
    · exact (impossible false (by change 0 < tagColorLoad F e color true; dsimp [x] at smaller; linarith)
        (rounded.1 smaller)).elim
    · exact eq
    · exact (impossible true (by change 0 < x; linarith) (rounded.2 larger)).elim
  exact ⟨half,by change tagColorLoad F e color true = 1/2; dsimp [x] at half; linarith⟩

/-- The successor selected by the executable tests has strictly smaller
ordinary mass and preserves all ordinary degrees. If no successor is
selected, every parent optimum freezes to the same half share. -/
theorem choose_correct (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c) (red : Bool → Fin n) (blue : Bool → Fin m)
    (f : Pinned G) (hf : f ∈ minimizers G c) (priced : 0 < lengthOf (G := G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (W : (Fin (G.nE+4) → ℕ) → ℕ) (exactW : EdgePriceQuery.ExactValue (tagNetwork e red blue) W)
    (parentDual : PinnedDuality G) (childDual : PinnedDuality (tagNetwork e red blue)) :
    let next := choose (test (G := G) (f.val (G.edge e).1) (f.val (G.edge e).2)
      (EdgePriceQuery.bill c f) W c e)
    match next with
    | some r =>
      InnerEuler (tagNetwork e red blue) (cornerCapacity c e r) ∧
      ordinaryMass (tagNetwork e red blue) (cornerCapacity c e r) + 1 = ordinaryMass G c ∧
      ∀ k, 0 < k → GridOpt (tagNetwork e red blue) (cornerCapacity c e r) k → GridOpt G c k
    | none =>
      ∀ F : Stock G, Optimal G c F →
        tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
        tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2 := by
  dsimp only
  let pass := test (G := G) (f.val (G.edge e).1) (f.val (G.edge e).2) (EdgePriceQuery.bill c f) W c e
  have spec := test_correct c e red blue f W exactW childDual
  cases result : choose pass with
  | none =>
    apply half_of_failed_tests c e unit eu red blue f hf priced banks parentDual childDual
    intro r ok
    have yes := (spec r).2 ok
    have no := fail_of_none result r
    change pass r = true at yes
    simp_all
  | some r =>
    have ok := (spec r).1 (pass_of_choice result)
    refine ⟨?_,?_,fun _ hk child => lift_pass c e unit red blue f priced banks r ok hk child⟩
    · intro v away
      rw [corner_degree c e unit red blue r v away]
      exact eu v away
    · simpa only [unit] using corner_ordinary_mass c e ord red blue r

end Multiflow.DoubleClique.Island.UnitEdgeDecision
