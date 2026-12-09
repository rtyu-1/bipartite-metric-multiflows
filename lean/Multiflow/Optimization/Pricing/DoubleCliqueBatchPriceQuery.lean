import Multiflow.Complexity.Pricing.DoubleCliqueAnchorQuery

/-! Search all still-unclassified physical edges in one perturbation.
Each nonfinal batch certifies a previously unknown positive edge. -/
namespace Multiflow.DoubleClique.Island.BatchPriceQuery
open EdgePriceQuery

variable {n m k : ℕ} {G : Network n m}

def scale (U : Finset (Fin k)) := 4 * U.card + 1

def probe (c : Fin k → ℕ) (U : Finset (Fin k)) (i : Fin k) : ℕ :=
  if i ∈ U then scale U * c i - 1 else scale U * c i

def weight (U : Finset (Fin G.nE)) (f : Pinned G) : ℕ := ∑ i ∈ U, edgeLength f i

def exposed (U : Finset (Fin G.nE)) (f : Pinned G) := U.filter (fun i => 0 < edgeLength f i)

def readPrice (W : (Fin k → ℕ) → ℕ) (base : ℕ) (c : Fin k → ℕ) (U : Finset (Fin k)) :=
  scale U * base - W (probe c U)

theorem weight_lt (U : Finset (Fin G.nE)) (f : Pinned G) : weight U f < scale U := by
  have le : ∑ i ∈ U, edgeLength f i ≤ ∑ _i ∈ U, 4 :=
    Finset.sum_le_sum (fun i _ => edgeLength_le_four f i)
  simpa [weight, scale, Nat.mul_comm, Nat.lt_succ_iff] using le

theorem cost_identity (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) (live : ∀ i ∈ U, 0 < c i)
    (f : Pinned G) : bill (probe c U) f + weight U f = scale U * bill c f := by
  classical
  have add (i : Fin G.nE) : probe c U i * edgeLength f i + (if i ∈ U then edgeLength f i else 0) =
      scale U * (c i * edgeLength f i) := by
    by_cases h : i ∈ U
    · have pos := Nat.mul_pos (show 0 < scale U by unfold scale; omega) (live i h)
      simp only [probe, if_pos h]
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_one_add_one pos.ne']
      exact Nat.mul_assoc _ _ _
    · simp [probe,h,Nat.mul_assoc]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => add i)
  simpa [bill, weight, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_mem] using sum

/-- A perturbed minimizing labeling is originally optimal and its total
price on U is the scalar difference. It maximizes that total among all old
optimal labelings, even if different optimal labelings expose different edges. -/
theorem batch_correct (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) (live : ∀ i ∈ U, 0 < c i)
    {g : Pinned G} (new : g ∈ minimizers G (probe c U)) :
    g ∈ minimizers G c ∧ readPrice W (W c) c U = weight U g ∧
      ∀ h ∈ minimizers G c, weight U h ≤ weight U g := by
  obtain ⟨f,old,wc⟩ := exactW c
  obtain ⟨q,qmin,wq⟩ := exactW (probe c U)
  have before := (minimum_iff c f).mp old
  have after := (minimum_iff _ g).mp new
  have base : bill c g = bill c f := by
    apply Nat.le_antisymm _ (before g)
    by_contra! bad
    have gap := Nat.mul_le_mul_left (scale U) (show bill c f + 1 ≤ bill c g by omega)
    rw [Nat.mul_add, Nat.mul_one] at gap
    have := cost_identity c U live g
    have := cost_identity c U live f
    have := after f
    have := weight_lt U g
    omega
  have original := (minimum_iff c g).mpr (fun h => base.trans_le (before h))
  have price := (after q).antisymm ((minimum_iff _ q).mp qmin g)
  refine ⟨original, ?_, ?_⟩
  · unfold readPrice
    rw [wc,wq,←price,←base,←cost_identity c U live g]
    omega
  · intro h hh
    have bc := (before h).antisymm ((minimum_iff c h).mp hh f)
    have gEq := cost_identity c U live g
    have hEq := cost_identity c U live h
    have := after h
    rw [base] at gEq
    rw [←bc] at hEq
    omega

private theorem mem_support (c : Fin G.nE → ℕ) (i : Fin G.nE) :
    0 < cutLength c i ↔ ∃ h ∈ minimizers G c, 0 < edgeLength h i := by
  classical
  have zero := cutLength_zero_iff c i
  simp only [←siteDist_eq_zero] at zero
  change cutLength c i = 0 ↔ ∀ h ∈ minimizers G c, edgeLength h i = 0 at zero
  simpa [Nat.pos_iff_ne_zero] using not_congr zero

noncomputable def support (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) :=
  U.filter (fun e => 0 < cutLength c e)

theorem batch_support (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) (live : ∀ i ∈ U, 0 < c i)
    {g : Pinned G} (new : g ∈ minimizers G (probe c U)) :
    exposed U g ⊆ support c U ∧ (exposed U g = ∅ ↔ support c U = ∅) := by
  obtain ⟨original,_,largest⟩ := batch_correct W exactW c U live new
  have sub : exposed U g ⊆ support c U := by
    intro e h
    obtain ⟨mem,pos⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem,(mem_support c e).mpr ⟨g,original,pos⟩⟩
  refine ⟨sub, ?_⟩
  constructor
  · intro empty
    apply Finset.eq_empty_of_forall_not_mem
    intro i hi
    obtain ⟨inU,marked⟩ := Finset.mem_filter.mp hi
    obtain ⟨h,hmin,positive⟩ := (mem_support c i).mp marked
    have zero : weight U g = 0 := Finset.sum_eq_zero (fun j hj => by
      by_contra! nz
      have mem : j ∈ exposed U g := Finset.mem_filter.mpr ⟨hj,Nat.pos_of_ne_zero nz⟩
      simp [empty] at mem)
    have lo : edgeLength h i ≤ weight U h := Finset.single_le_sum (fun j _ => Nat.zero_le _) inU
    have := largest h hmin
    omega
  · intro empty
    exact Finset.subset_empty.mp (empty ▸ sub)

/-- A zero scalar answer excludes every candidate. -/
theorem readPrice_zero_iff (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) (live : ∀ i ∈ U, 0 < c i) :
    readPrice W (W c) c U = 0 ↔ support c U = ∅ := by
  obtain ⟨g,new,_⟩ := exactW (probe c U)
  rw [(batch_correct W exactW c U live new).2.1, ←(batch_support W exactW c U live new).2]
  simp [weight, exposed, Finset.filter_eq_empty_iff, Finset.sum_eq_zero_iff]

/-- Each visit calls the minimizing-label oracle once. Remove every edge
exposed by that one labeling before the next visit. -/
def scanAux (witness : (Fin G.nE → ℕ) → Pinned G) (c : Fin G.nE → ℕ) :
    ℕ → Finset (Fin G.nE) → Finset (Fin G.nE) × ℕ
  | 0, _ => (∅, 0)
  | fuel+1, U =>
    if U = ∅ then (∅, 0) else
      let A := exposed U (witness (probe c U))
      if A = ∅ then (∅, 1) else
        let tail := scanAux witness c fuel (U \ A)
        (A ∪ tail.1, tail.2 + 1)

def scan (witness : (Fin G.nE → ℕ) → Pinned G) (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nE)) := scanAux witness c U.card U

private theorem scanAux_correct (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (witness : (Fin G.nE → ℕ) → Pinned G) (correct : ∀ d, witness d ∈ minimizers G d)
    (c : Fin G.nE → ℕ) (fuel : ℕ) (U : Finset (Fin G.nE)) (enough : U.card ≤ fuel)
    (live : ∀ i ∈ U, 0 < c i) :
    (scanAux witness c fuel U).1 = support c U ∧
      (scanAux witness c fuel U).2 ≤ (support c U).card + 1 := by
  induction fuel generalizing U with
  | zero =>
    have eq : U = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [eq,scanAux,support]
  | succ fuel ih =>
    by_cases empty : U = ∅
    · simp [empty,scanAux,support]
    let A := exposed U (witness (probe c U))
    have cert := batch_support W exactW c U live (correct (probe c U))
    have sub : A ⊆ support c U := cert.1
    have inside : A ⊆ U := Finset.filter_subset _ _
    by_cases stop : A = ∅
    · have none := cert.2.mp stop
      change exposed U (witness (probe c U)) = ∅ at stop
      simp [scanAux,empty,stop,none]
    · have posA : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr stop)
      have decrease := Finset.card_sdiff_add_card_eq_card inside
      have rec := ih (U \ A) (by omega) (fun e he => live e (Finset.mem_sdiff.mp he).1)
      have tailSet : support c (U \ A) = support c U \ A := by
        ext e
        simp [support, and_right_comm]
      rw [tailSet] at rec
      have count := Finset.card_sdiff_add_card_eq_card sub
      have join : A ∪ (support c U \ A) = support c U := by
        ext e
        by_cases h : e ∈ A <;> simp [h, fun he : e ∈ A => sub he]
      have nonempty : exposed U (witness (probe c U)) ≠ ∅ := stop
      simp only [scanAux, if_neg empty, if_neg nonempty]
      change A ∪ (scanAux witness c fuel (U \ A)).1 = support c U ∧
        (scanAux witness c fuel (U \ A)).2 + 1 ≤ (support c U).card + 1
      rw [rec.1, join]
      exact ⟨rfl, by omega⟩

/-- All positive edges in the initial unknown set are discovered in at most
one more perturbed witness query than the number of positive edges in that
set. The final all-zero batch is included in the count. -/
theorem scan_correct (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (witness : (Fin G.nE → ℕ) → Pinned G) (correct : ∀ d, witness d ∈ minimizers G d)
    (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) (live : ∀ i ∈ U, 0 < c i) :
    (scan witness c U).1 = support c U ∧ (scan witness c U).2 ≤ (support c U).card + 1 :=
  scanAux_correct W exactW witness correct c U.card U (le_refl _) live

section ScalarScan

variable (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)
variable (exactW : ∀ H, ExactValue H (W H))

/-- Package the computed labels, with their proof of pinning erased at runtime.
One evaluation makes one scalar query on the augmented network. -/
def scalarWitness (G : Network n m) (d : Fin G.nE → ℕ) : Pinned G :=
  let H := AnchorQuery.network G (AnchorQuery.allAnchors G)
  ⟨(AnchorQuery.witness G d (W H)).2, by
    obtain ⟨f,_,answer⟩ := AnchorQuery.witness_correct d (W H) (exactW H)
    rw [answer]
    exact f.property⟩

theorem scalarWitness_minimizes (G : Network n m) (d : Fin G.nE → ℕ) :
    scalarWitness W exactW G d ∈ minimizers G d := by
  let H := AnchorQuery.network G (AnchorQuery.allAnchors G)
  obtain ⟨f,original,answer⟩ := AnchorQuery.witness_correct d (W H) (exactW H)
  have eq : scalarWitness W exactW G d = f := by
    apply Subtype.ext
    exact congrArg Prod.snd answer
  rwa [eq]

/-- Executable batch discovery supplied with scalar values only. -/
def scanValues (G : Network n m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) :=
  scan (scalarWitness W exactW G) c U

/-- Each counted visit now evaluates the scalar oracle on one augmented
physical graph. No separate unperturbed value query is needed to stop. -/
theorem scanValues_correct (G : Network n m) (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nE)) (live : ∀ i ∈ U, 0 < c i) :
    (scanValues W exactW G c U).1 = support c U ∧
      (scanValues W exactW G c U).2 ≤ (support c U).card + 1 :=
  scan_correct (W G) (exactW G) _ (scalarWitness_minimizes W exactW G) c U live

end ScalarScan

end Multiflow.DoubleClique.Island.BatchPriceQuery
