import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery
import Multiflow.Center.ExteriorLabels.DoubleCliqueLabelSignatures

/-! Recover an optimal pinned labeling's root distances using one scalar
query on a physical network. Anchors are listed from highest to lowest place;
each new edge joins its vertex to its specified original terminal. -/
namespace Multiflow.DoubleClique.Island.AnchorQuery
open EdgePriceQuery LabelQuery

variable {n m : ℕ} {G : Network n m}

abbrev Anchor (G : Network n m) := Fin G.nV × Terminal n m

def network (G : Network n m) (anchors : List (Anchor G)) : Network n m where
  nV := G.nV
  nE := G.nE + anchors.length
  terminal := G.terminal
  terminal_injective := G.terminal_injective
  edge := Fin.addCases G.edge (fun i =>
    let a := anchors.get i
    (G.terminal a.2, a.1))

/-- Capacity of an anchor edge, starting from the most significant place. -/
def place : (k : ℕ) → Fin k → ℕ
  | 0 => Fin.elim0
  | k+1 => Fin.cases (LabelQuery.scale k) (place k)

def capacity (c : Fin G.nE → ℕ) (anchors : List (Anchor G)) :
    Fin (network G anchors).nE → ℕ :=
  Fin.addCases (fun i => LabelQuery.scale anchors.length * c i) (place anchors.length)

def digits (anchors : List (Anchor G)) (f : Pinned G) : List Digit :=
  anchors.map (fun a => rootDistanceDigit a.2 (f.val a.1))

private theorem sum_places {α : Type} (as : List α) (d : α → Digit) :
    (∑ i : Fin as.length, place as.length i * (d (as.get i)).val) =
      encode (as.map d) := by
  induction as with
  | nil => simp [encode]
  | cons a as ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simpa [place, encode, Nat.mul_comm] using congrArg
      (fun z => (d a).val * LabelQuery.scale as.length + z) ih

/-- The augmented physical network has exactly the scalar objective used
by the digit reader, for every pinned labeling of the original vertices. -/
theorem bill_network (c : Fin G.nE → ℕ) (anchors : List (Anchor G)) (f : Pinned G) :
    bill (G := network G anchors) (capacity c anchors) f =
      augmented (bill c f) (digits anchors f) := by
  unfold bill
  change (∑ i : Fin (G.nE + anchors.length), _) = _
  rw [Fin.sum_univ_add]
  have old (i : Fin G.nE) :
      capacity c anchors (i.castAdd anchors.length) *
        edgeLength (G := network G anchors) f (i.castAdd anchors.length) =
      LabelQuery.scale anchors.length * (c i * edgeLength f i) := by
    simp [capacity, edgeLength, network, Nat.mul_assoc]
  have extra (i : Fin anchors.length) :
      capacity c anchors (i.natAdd G.nE) *
        edgeLength (G := network G anchors) f (i.natAdd G.nE) =
      place anchors.length i *
        (rootDistanceDigit (anchors.get i).2 (f.val (anchors.get i).1)).val := by
    simp [capacity, edgeLength, network, f.property, rootDistanceDigit]
  simp_rw [old, extra]
  rw [← Finset.mul_sum, sum_places anchors (fun a => rootDistanceDigit a.2 (f.val a.1))]
  simp [augmented, digits, Nat.mul_comm]

/-- Four is the diameter of Γ, so this many binary comparisons suffice
for the leading, unperturbed objective. -/
def searchBits {k : ℕ} (c : Fin k → ℕ) : ℕ :=
  (4 * ∑ i, c i).log2 + 1

theorem bill_lt_search (c : Fin G.nE → ℕ) (f : Pinned G) :
    bill c f < 2^searchBits c := by
  apply lt_of_le_of_lt _ Nat.lt_log2_self
  calc
    bill c f ≤ ∑ e, c e * 4 := Finset.sum_le_sum fun e _ =>
      Nat.mul_le_mul_left (c e) (edgeLength_le_four f e)
    _ = 4 * ∑ e, c e := by rw [← Finset.sum_mul, Nat.mul_comm]

/-- A single value on the augmented physical network yields an optimum of
the original graph and exactly the ordered root distances of one witness. -/
theorem readValue_network (c : Fin G.nE → ℕ) (anchors : List (Anchor G))
    (W : (Fin (network G anchors).nE → ℕ) → ℕ) (exactW : ExactValue (network G anchors) W)
    (bits : ℕ) (bound : ∀ f : Pinned G, bill c f < 2^bits) :
    ∃ f ∈ minimizers G c, readValue bits anchors.length (W (capacity c anchors)) =
      (bill c f, digits anchors f) := by
  obtain ⟨f, hf, value⟩ := exactW (capacity c anchors)
  have least := (minimum_iff (capacity c anchors) f).mp hf
  have scored (h : Pinned G) : augmented (bill c f) (digits anchors f) ≤
      augmented (bill c h) (digits anchors h) := by
    simpa only [bill_network] using least h
  have widths (h : Pinned G) : (digits anchors h).length = (digits anchors f).length := by
    simp [digits]
  refine ⟨f, (minimum_iff c f).mpr (minimum_cost (bill c) (digits anchors) f widths scored), ?_⟩
  rw [value, bill_network]
  simpa only [digits, List.length_map] using
    (readValue_augmented (digits anchors f) (bound f))

/-- A convenient total anchor list. The lower-level query also accepts
a list restricted to the vertices of interest. -/
def allAnchors (G : Network n m) : List (Anchor G) :=
  let roots : List (Terminal n m) :=
    (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr
  (List.finRange G.nV).flatMap fun v => roots.map (fun t => (v, t))

theorem mem_allAnchors (G : Network n m) (v : Fin G.nV) (t : Terminal n m) :
    (v, t) ∈ allAnchors G := by
  unfold allAnchors
  apply List.mem_flatMap.mpr
  refine ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨t, ?_, rfl⟩⟩
  cases t <;> simp

/-- Recover all sites of one original optimal pinned labeling from one
scalar query, including sites of vertices with no incident edges. -/
def witness (G : Network n m) (c : Fin G.nE → ℕ)
    (W : (Fin (network G (allAnchors G)).nE → ℕ) → ℕ) :
    ℕ × (Fin G.nV → Site n m) :=
  let anchors := allAnchors G
  let r := readValue (searchBits c) anchors.length (W (capacity c anchors))
  (r.1, recoverSite anchors r.2)

theorem witness_correct (c : Fin G.nE → ℕ)
    (W : (Fin (network G (allAnchors G)).nE → ℕ) → ℕ)
    (exactW : ExactValue (network G (allAnchors G)) W) :
    ∃ f ∈ minimizers G c, witness G c W = (bill c f, f.val) := by
  obtain ⟨f, hf, hr⟩ := readValue_network c (allAnchors G) W exactW
    (searchBits c) (bill_lt_search c)
  refine ⟨f, hf, ?_⟩
  simp only [witness]
  rw [hr]
  congr 1
  funext v
  exact recoverSite_exact (allAnchors G) f.val v (mem_allAnchors G v)

end Multiflow.DoubleClique.Island.AnchorQuery
