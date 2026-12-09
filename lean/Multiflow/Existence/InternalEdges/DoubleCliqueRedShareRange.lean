import Multiflow.Existence.InternalEdges.DoubleCliqueRedShareInterval
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedTagLift
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgeDecision

/-! The range of red traffic in optimal stocks on the original physical edge. -/
namespace Multiflow.DoubleClique.Island.RedShareInterval

variable {n m : ℕ} {G : Network n m}

/-- Red traffic actually sent by an optimum of the original network. -/
def shares (c : Fin G.nE → ℕ) (e : Fin G.nE) : Set ℝ :=
  {x | ∃ F : Stock G, Optimal G c F ∧ tagColorLoad F e (fun p => terminalBlue p.src) false = x}

private theorem original_cut (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (unit : c e = 1) (f : Pinned G) (hf : f ∈ minimizers G c)
    (priced : 0 < lengthOf (G := G) f.val e) (red : Bool → Fin n) (blue : Bool → Fin m)
    (bank : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    {x : ℝ} (attain : x ∈ shares c e) :
    0≤x ∧ x≤1 ∧ Reaches (tagNetwork e red blue) (tagCapacity c e x) (pinnedCost c f + 2) ∧
      ∀ color : Bool, 0<(if color then 1-x else x) →
        TagColorAllowed color (f.val (G.edge e).1) (f.val (G.edge e).2) := by
  obtain ⟨F,opt,rfl⟩ := attain
  let color : Route G → Bool := fun p => terminalBlue p.src
  have tight := tight_at_minimizer c (pinned_minmax G hn hm) opt hf
  have full := full_of_positive_price (pinned_admissible f.val f.property) opt.1 tight priced
  have lo := tagColorLoad_nonneg F opt.1.1 e color false
  have nn := tagColorLoad_nonneg F opt.1.1 e color true
  have total := tagColorLoad_add F e color
  rw [full,unit,Nat.cast_one] at total
  refine ⟨lo,by change tagColorLoad F e color false ≤ 1; linarith,
    tight ▸ reaches_tagged_at_bank c e unit red blue F opt.1 full f tight bank,?_⟩
  intro b pos
  apply tagColorAllowed_of_traffic c F opt.1 e f tight bank b
  cases b with
  | false => exact pos
  | true =>
    change 0 < 1 - tagColorLoad F e color false at pos
    change 0 < tagColorLoad F e color true
    linarith

private theorem half_grid {i : ℕ} (hi : i≤2) :
    (i:ℝ)/2 ∈ ({0,1/2,1}:Set ℝ) := by
  have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl|rfl|rfl <;> norm_num

/-- Lemma 6.2. The exact set of red shares attainable by physical optima
is a nonempty closed interval, and both its endpoints lie in the half-grid. -/
theorem original_range (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e)
    (f : Pinned G) (hf : f ∈ minimizers G c) (priced : 0 < lengthOf (G:=G) f.val e)
    (core : CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2)) :
    ∃ α β : ℝ, α≤β ∧ α∈({0,1/2,1}:Set ℝ) ∧ β∈({0,1/2,1}:Set ℝ) ∧
      shares c e = Set.Icc α β := by
  have pn : 0<n := by omega
  have pm : 0<m := by omega
  have different : f.val (G.edge e).1 ≠ f.val (G.edge e).2 := by
    intro same
    have zero := (siteDist_eq_zero _ _).2 same
    simp [lengthOf,zero] at priced
  obtain ⟨red,blue,bank⟩ := TagRewards.exists_bankShape hn hm core.1 core.2 different
  obtain ⟨v,hv⟩ := pinnedCost_integer_of_euler c eu f
  obtain ⟨a,b,al,bl,interval⟩ := legal_tagged_interval pn pm c eu e unit red blue f (v+2)
  have target : ((v+2 : ℕ) : ℝ)=pinnedCost c f+2 := by rw [hv]; norm_num
  have range (x : ℝ) : x∈shares c e ↔ (a:ℝ)≤2*x ∧ 2*x≤b := by
    rw [←interval,target]
    constructor
    · exact original_cut pn pm c e unit f hf priced red blue bank
    · rintro ⟨_,_,hit,allowed⟩
      obtain ⟨F,fit,tight,share⟩ := (MixedTagLift.reaches_iff c e unit ord f red blue bank priced x allowed).mp hit
      exact ⟨F,optimal_of_dual (pinned_admissible f.val f.property) fit tight,share⟩
  obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price c (pinned_minmax G pn pm)
  obtain ⟨lo,hi⟩ := (range _).mp ⟨F,opt,rfl⟩
  refine ⟨a/2,b/2,by linarith,half_grid al,half_grid bl,?_⟩
  ext x
  change _ ↔ (a:ℝ)/2≤x ∧ x≤(b:ℝ)/2
  rw [range]
  constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith

/-- If neither legal pure cut reaches the offset price, every physical
optimum sends exactly one half of each color across the edge. -/
theorem half_of_no_pure_cut (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (e : Fin G.nE) (unit : c e=1) (f : Pinned G) (hf : f ∈ minimizers G c)
    (priced : 0 < lengthOf (G:=G) f.val e) (red : Bool → Fin n) (blue : Bool → Fin m)
    (bank : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (fail : ∀ r, ¬UnitEdgeDecision.Pass c e red blue f r)
    (F : Stock G) (opt : Optimal G c F) :
    tagColorLoad F e (fun p => terminalBlue p.src) false=1/2 ∧
      tagColorLoad F e (fun p => terminalBlue p.src) true=1/2 :=
  UnitEdgeDecision.half_of_failed_tests c e unit eu red blue f hf priced bank
    (pinned_minmax G hn hm) (pinned_minmax _ hn hm) fail F opt

end Multiflow.DoubleClique.Island.RedShareInterval
