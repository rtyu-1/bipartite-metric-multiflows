import Multiflow.Algorithm.Recursion.DoubleCliqueMixedTagLiftGeometry
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedTagLiftLedger
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! The physical cut of a positive unit edge at an arbitrary legal red share. -/
namespace Multiflow.DoubleClique.Island.MixedTagLift

open CornerPackets

variable {n m : ℕ} {G : Network n m}

private theorem tagIndex_inj {g b h a : Bool} (eq : tagIndex g b = tagIndex h a) :
    (g,b) = (h,a) := by
  cases g <;> cases b <;> cases h <;> cases a <;> first | rfl | contradiction

private theorem supported_load_pos {H : Network n m} (S : Stock H) (nn : ∀ z ∈ S, 0 ≤ z.2)
    {p : Route H} (supp : supported S p) {j : Fin H.nE} (used : p.uses j) :
    0 < load S j := by
  obtain ⟨w,mem,pos⟩ := supp
  let mass (z : Route H × ℝ) := if z.1.uses j then z.2 else 0
  have nonneg (a : ℝ) (ha : a ∈ S.map mass) : 0 ≤ a := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    dsimp [mass]
    split <;> first | exact nn _ hz | rfl
  have bound := List.single_le_sum nonneg (mass (p,w)) (List.mem_map_of_mem mem)
  change (if p.uses j then w else 0) ≤ load S j at bound
  exact pos.trans_le (by simpa [used] using bound)

/-- Every tight stock at a real share lifts to an optimum on the physical graph
with both prescribed color loads. A common denominator of the input survives. -/
theorem lift (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (f : Pinned G) (red : Bool → Fin n) (blue : Bool → Fin m)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (hp : 0 < lengthOf (G:=G) f.val e) (x : ℝ)
    (allowed : ∀ b : Bool, 0 < (if b then 1-x else x) →
      TagColorAllowed b (f.val (G.edge e).1) (f.val (G.edge e).2))
    (S : Stock (tagNetwork e red blue)) (nn : ∀ z ∈ S, 0 ≤ z.2)
    (cap : ∀ j, load S j ≤ tagCapacity c e x j) (target : pinnedCost c f + 2 ≤ value S)
    (k : ℕ) (grid : OnGrid k S) :
    ∃ F : Stock G, Optimal G c F ∧ OnGrid k F ∧ value F = pinnedCost c f ∧
      ∀ b : Bool, tagColorLoad F e (fun p => terminalBlue p.src) b = if b then 1-x else x := by
  let tag := fun g b => (tagIndex g b).natAdd G.nE
  let share := fun b : Bool => if b then 1-x else x
  have attain : taggedPrice c e red blue (tagPin e red blue f) x ≤ value S :=
    (TagRewards.bankShape_offset c e unit red blue f banks x).trans_le target
  have sat (g b) : load S (tag g b) = share b := tag_saturated e red blue f c banks S nn cap attain g b
  have total : share false + share true = 1 := by dsimp [share]; ring
  obtain ⟨F,feas,onGrid,reward,charges⟩ := MixedTagLedger.recover (H:=tagNetwork e red blue)
    c e unit (fun j => j.castAdd 4) tag share total S k nn grid sat
    (fun j => by simpa [tagCapacity] using cap (j.castAdd 4))
    (fun p sp g a h b hg hh => tagIndex_inj
      (tag_unique e red blue f c unit banks hp (route_tight e red blue f c S nn cap attain sp) hg hh))
    (fun p _ plain => by
      have no (j : Fin 4) : j.natAdd G.nE ∉ p.steps.map Prod.fst := by
        obtain ⟨g,b,rfl⟩ := tag_exhaustive j
        exact fun mem => Bool.noConfusion ((plain g b).symm.trans (List.contains_iff_mem.mpr mem))
      exact ⟨(CornerColorPackets.plain p no).val,(CornerColorPackets.plain p no).property⟩)
    (fun b p supp used => restore_pair e red blue f c unit banks hp S nn cap attain ord b
      (allowed b ((supported_load_pos S nn (supp false) (used false)).trans_eq (sat false b))) p supp used)
  have adm := pinned_admissible f.val f.property
  have upper : value F ≤ pinnedCost c f := weakDuality adm feas
  have tight := upper.antisymm (by linarith)
  have full := full_of_positive_price adm feas tight hp
  rw [unit] at full
  have both := tagColorLoad_add F e (fun p => terminalBlue p.src)
  rw [full,Nat.cast_one] at both
  have r := charges false
  have b := charges true
  dsimp [share] at r b
  refine ⟨F,optimal_of_dual adm feas tight,onGrid,tight,?_⟩
  intro col
  cases col <;> dsimp <;> linarith

/-- A prescribed red share occurs in an optimum exactly when the cut instance
attains the offset price. The repository uses the metric with same-color reward two. -/
theorem reaches_iff (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (f : Pinned G) (red : Bool → Fin n) (blue : Bool → Fin m)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (hp : 0 < lengthOf (G:=G) f.val e) (x : ℝ)
    (allowed : ∀ b : Bool, 0 < (if b then 1-x else x) →
      TagColorAllowed b (f.val (G.edge e).1) (f.val (G.edge e).2)) :
    Reaches (tagNetwork e red blue) (tagCapacity c e x) (pinnedCost c f + 2) ↔
    ∃ F : Stock G, Feasible G c F ∧ value F = pinnedCost c f ∧
      tagColorLoad F e (fun p => terminalBlue p.src) false = x := by
  constructor
  · rintro ⟨S,nn,cap,target⟩
    obtain ⟨F,opt,_,val,colors⟩ := lift c e unit ord f red blue banks hp x allowed S nn cap target 0
      (fun _ _ => ⟨0,by simp⟩)
    exact ⟨F,opt.1,val,colors false⟩
  · rintro ⟨F,feas,val,redShare⟩
    have full := full_of_positive_price (pinned_admissible f.val f.property) feas val hp
    simpa only [redShare,val] using reaches_tagged_at_bank c e unit red blue F feas full f val banks

/-- Feasible cut-flow values in the doubled metric of the paper. -/
def doubledValues (H : Network n m) (C : Fin H.nE → ℝ) : Set ℝ :=
  {v | ∃ S : Stock H, (∀ z ∈ S, 0 ≤ z.2) ∧ (∀ j, load S j ≤ C j) ∧ 2 * value S = v}

/-- Lemma 6.1 with the cut optimum stated as the attained greatest feasible
value, and the original optimum measured in the paper's doubled metric. -/
theorem cutting_unit_edge (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (ord : IsOrdinaryEdge G e) (f : Pinned G) (minimum : ∀ h : Pinned G, pinnedCost c f ≤ pinnedCost c h)
    (red : Bool → Fin n) (blue : Bool → Fin m)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (hp : 0 < lengthOf (G:=G) f.val e) (x : ℝ)
    (allowed : ∀ b : Bool, 0 < (if b then 1-x else x) →
      TagColorAllowed b (f.val (G.edge e).1) (f.val (G.edge e).2)) :
    let W := 2 * pinnedCost c f
    2 * taggedPrice c e red blue (tagPin e red blue f) x = W + 4 ∧
    ((∃ F : Stock G, Optimal G c F ∧ tagColorLoad F e (fun p => terminalBlue p.src) false = x) ↔
      IsGreatest (doubledValues (tagNetwork e red blue) (tagCapacity c e x)) (W + 4)) ∧
    (∀ (k : ℕ) (S : Stock (tagNetwork e red blue)), (∀ z ∈ S, 0 ≤ z.2) →
      (∀ j, load S j ≤ tagCapacity c e x j) → 2 * value S = W + 4 → OnGrid k S →
      ∃ F : Stock G, Optimal G c F ∧ OnGrid k F ∧ 2 * value F = W ∧
        tagColorLoad F e (fun p => terminalBlue p.src) false = x) := by
  dsimp only
  have offset := TagRewards.bankShape_offset c e unit red blue f banks x
  have childUpper (S : Stock (tagNetwork e red blue)) (nn : ∀ z ∈ S, 0 ≤ z.2)
      (cap : ∀ j, load S j ≤ tagCapacity c e x j) : value S ≤ pinnedCost c f + 2 :=
    (realWeakDuality _ (pinned_admissible _ (tagPin e red blue f).property) S nn _ cap).trans_eq offset
  have iff := reaches_iff c e unit ord f red blue banks hp x allowed
  have adm := pinned_admissible f.val f.property
  obtain ⟨F₀,h,nn,cap,val⟩ := pinned_minmax G (Nat.zero_lt_of_lt (red false).isLt) (Nat.zero_lt_of_lt (blue false).isLt)
    (fun j => (c j : ℝ)) (fun j => Nat.cast_nonneg _)
  have feas₀ : Feasible G c F₀ := ⟨nn,cap⟩
  have lower : pinnedCost c f ≤ value F₀ := (minimum h).trans_eq val.symm
  refine ⟨by linarith,⟨?_,?_⟩,?_⟩
  · rintro ⟨F,opt,share⟩
    have v : value F = pinnedCost c f := (weakDuality adm opt.1).antisymm
      (lower.trans (opt.2 F₀ feas₀))
    obtain ⟨S,snn,scap,st⟩ := iff.mpr ⟨F,opt.1,v,share⟩
    refine ⟨⟨S,snn,scap,by linarith [childUpper S snn scap]⟩,?_⟩
    rintro _ ⟨T,tnn,tcap,rfl⟩
    linarith [childUpper T tnn tcap]
  · intro greatest
    obtain ⟨S,snn,scap,v⟩ := greatest.1
    obtain ⟨F,feas,price,share⟩ := iff.mp ⟨S,snn,scap,by linarith⟩
    exact ⟨F,optimal_of_dual adm feas price,share⟩
  · intro k S snn scap v grid
    obtain ⟨F,opt,onGrid,price,color⟩ := lift c e unit ord f red blue banks hp x allowed S snn scap
      (by linarith) k grid
    exact ⟨F,opt,onGrid,by rw [price],color false⟩

end Multiflow.DoubleClique.Island.MixedTagLift
