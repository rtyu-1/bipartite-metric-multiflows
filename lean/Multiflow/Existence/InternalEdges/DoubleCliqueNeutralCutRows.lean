import Multiflow.Existence.InternalEdges.DoubleCliqueCutDirections

/-! Select the physical owners of a neutral island once, for every
subsequent share direction, and construct their signed cutoff rows. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset CutParity

private def flags (r b : Bool) : Kind :=
  if r then (if b then .both else .red) else (if b then .blue else .none)

private theorem flags_balanced (r b : Bool) (x y : ℝ) :
    balanced (flags r b) x y ↔ (r = true → x = 0) ∧ (b = true → y = 0) := by
  cases r <;> cases b <;> simp [flags,balanced]

private theorem owner {p : ℕ} (a : Fin p) (A : Finset (Fin p)) (small : A.card ≤ 1) :
    ∃ i : Fin p, ∀ x : Fin p → ℝ, (A.Nonempty → x i = 0) ↔ ∀ j ∈ A, x j = 0 := by
  classical
  by_cases some : A.Nonempty
  · obtain ⟨i,hi⟩ := some
    refine ⟨i,fun x => ⟨?_,fun h _ => h i hi⟩⟩
    intro h j hj
    rw [Finset.card_le_one.mp small j hj i hi]
    exact h ⟨i,hi⟩
  · exact ⟨a,fun x => ⟨fun _ j hj => (some ⟨j,hj⟩).elim,fun _ h => (some h).elim⟩⟩

private theorem balance_double (k : Kind) (x y : ℝ) :
    balanced k (2*x) (2*y) ↔ balanced k x y := by
  cases k <;> simp [balanced]

theorem choose_neutral_equations {p q : ℕ} (a0 : Fin p) (b0 : Fin q)
    (A : Finset (Fin p)) (B : Finset (Fin q)) (ha : A.card ≤ 1) (hb : B.card ≤ 1) :
    ∃ a b k, k ≠ .difference ∧ ∀ (x : Fin p → ℝ) (y : Fin q → ℝ),
      balanced k (x a) (y b) ↔ (∀ i ∈ A, x i = 0) ∧ (∀ j ∈ B, y j = 0) := by
  classical
  obtain ⟨a,ar⟩ := owner a0 A ha
  obtain ⟨b,br⟩ := owner b0 B hb
  refine ⟨a,b,flags (decide A.Nonempty) (decide B.Nonempty),?_,?_⟩
  · unfold flags
    split <;> split <;> decide
  · intro x y
    simp only [flags_balanced,decide_eq_true_eq,ar,br]

def CutBank.withOwners {n m : ℕ} {G : Network n m} {E : Type*} (L : CutBank G E)
    (a : Fin L.p) (b : Fin L.q) (k : Kind) : CutBank G E :=
  {L with redOwner := a, blueOwner := b, kind := k}

variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)
  (P : Fin G.nE → Prop) [DecidablePred P] (L : CutBank G {e // P e})
  (label : Fin G.nE → Bool → Terminal L.p L.q) (base : ↥L.vertices)
  (conn : ∀ v : ↥L.vertices, ∃ xs, G.WalksTo base.val xs v.val ∧ ∀ w ∈ xs.map Prod.snd, w ∈ L.vertices)

/-- For the active root sets returned by the strict local optimum theorem,
the sparse homogeneous equations are equivalent to annihilating every
selected physical root row. Tightness at half is obtained on the same
signed matrix. -/
theorem neutral_cut_rows (unit : ∀ e : {j // P j}, c e.val ≤ 1)
    (fixed : ∀ e, 0 < stub G c L.vertices e → ¬ P e → label e true = label e false)
    (zero : ∀ e, label e false = L.zeroLabel e)
    (red : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val true = .inl (L.redTag e))
    (blue : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val false = .inr (L.blueTag e))
    (A : Finset (Fin L.p)) (B : Finset (Fin L.q)) (smallA : A.card ≤ 1) (smallB : B.card ≤ 1) :
    let J := physicalIsland G L.vertices label base conn
    let N := cutTest G c L.vertices label (fun e => decide (P e)) (selectEdge P) J .center
    let C := shareCap G c L.vertices label (fun e => decide (P e)) (extendShare (selectEdge P) (fun _ => 1/2))
    (∀ i ∈ A, dominance (fun a => J.rootMass C (.inl a)) i = 0) →
    (∀ j ∈ B, dominance (fun b => J.rootMass C (.inr b)) j = 0) →
    ∃ (a : Fin L.p) (b : Fin L.q) (k : Kind), k ≠ .difference ∧
      let bank := (L.withOwners a b k).bank c Subtype.val
      tight bank ∧ ∀ z, homogeneous bank z ↔
        (∀ i ∈ A, dominance (fun a => J.rootMass (N.change z) (.inl a)) i = 0) ∧
        (∀ j ∈ B, dominance (fun b => J.rootMass (N.change z) (.inr b)) j = 0) := by
  classical
  dsimp only
  intro ha hb
  obtain ⟨a,ar⟩ := owner L.redOwner A smallA
  obtain ⟨b,br⟩ := owner L.blueOwner B smallB
  let k := flags (decide A.Nonempty) (decide B.Nonempty)
  let K := L.withOwners a b k
  have selected (x : Fin L.p → ℝ) (y : Fin L.q → ℝ) :
      balanced k (x a) (y b) ↔ (∀ i ∈ A, x i = 0) ∧ (∀ j ∈ B, y j = 0) := by
    simp only [k,flags_balanced,decide_eq_true_eq,ar,br]
  refine ⟨a,b,k,?_,?_,?_⟩
  · dsimp [k,flags]
    split <;> split <;> decide
  · obtain ⟨r,s⟩ := labeled_dominance c P K label base conn unit fixed zero red blue (fun _ => 1/2)
    dsimp only [K,CutBank.withOwners] at r s
    have h := (selected _ _).mpr ⟨ha,hb⟩
    rw [r,s] at h
    exact (balance_double k _ _).mp h
  · intro z
    obtain ⟨r,s⟩ := labeled_direction c P K label base conn .center unit fixed zero red blue z
    dsimp only [K,CutBank.withOwners] at r s
    rw [← selected, r, s, balance_double]
    rfl

end Multiflow.DoubleClique.Island.SignedRows
