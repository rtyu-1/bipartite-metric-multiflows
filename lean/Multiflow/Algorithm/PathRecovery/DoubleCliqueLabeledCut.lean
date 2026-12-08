import Multiflow.Algorithm.FlowAssembly.DoubleCliqueRootShares
import Multiflow.Existence.InternalEdges.DoubleCliqueCutTests

/-! Identify the measured physical root masses with the masses used in
the signed incidence count, with one coordinate per selected supply edge. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset CutParity
variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)
  (P : Fin G.nE → Prop) [DecidablePred P]

def selectEdge (e : Fin G.nE) : Option {j // P j} := if h : P e then some ⟨e,h⟩ else none

private theorem sum_selected (f : (e : Fin G.nE) → P e → ℝ) :
    (∑ e, if h : P e then f e h else 0) = ∑ e : {j // P j}, f e e.property := by
  let g (e : Fin G.nE) := if h : P e then f e h else 0
  have a (e : {j // P j}) : g e.val = f e e.property := dif_pos e.property
  have b (e : {j // ¬ P j}) : g e.val = 0 := dif_neg e.property
  simpa only [a,b,sum_const_zero,add_zero] using (Fintype.sum_subtype_add_sum_subtype P g).symm

variable (L : CutBank G {e // P e})
  (label : Fin G.nE → Bool → Terminal L.p L.q)
  (base : ↥L.vertices) (conn : ∀ v : ↥L.vertices, ∃ xs, G.WalksTo base.val xs v.val ∧
    ∀ w ∈ xs.map Prod.snd, w ∈ L.vertices)

/-- The factor two comes from using both copies in the doubled island.
Sleeves outside this cut contribute zero because their physical stub has
zero capacity. -/
theorem labeled_root_masses
    (fixed : ∀ e, 0 < stub G c L.vertices e → ¬ P e → label e true = label e false)
    (zero : ∀ e, label e false = L.zeroLabel e)
    (red : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val true = .inl (L.redTag e))
    (blue : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val false = .inr (L.blueTag e))
    (x : {j // P j} → ℝ) :
    let J := physicalIsland G L.vertices label base conn
    let C := shareCap G c L.vertices label (fun e => decide (P e)) (extendShare (selectEdge P) x)
    (∀ i, J.rootMass C (.inl i) = 2 * L.redMass c Subtype.val x i) ∧
    (∀ j, J.rootMass C (.inr j) = 2 * L.blueMass c Subtype.val x j) := by
  let r (e : Fin G.nE) := if h : P e then L.redTag ⟨e,h⟩ else L.redOwner
  let b (e : Fin G.nE) := if h : P e then L.blueTag ⟨e,h⟩ else L.blueOwner
  have hr (e) (hp : 0 < stub G c L.vertices e) (he : decide (P e) = true) : label e true = .inl (r e) := by
    have h := of_decide_eq_true he
    simpa [r,h] using red ⟨e,h⟩ hp
  have hb (e) (hp : 0 < stub G c L.vertices e) (he : decide (P e) = true) : label e false = .inr (b e) := by
    have h := of_decide_eq_true he
    simpa [b,h] using blue ⟨e,h⟩ hp
  have hf (e) (hp : 0 < stub G c L.vertices e) (he : decide (P e) = false) := fixed e hp (of_decide_eq_false he)
  dsimp only
  constructor
  · intro i
    rw [physical_red_mass G c L.vertices label _ base conn hf r b hr hb]
    unfold CutBank.redMass CutBank.redLoad shift
    simp only [zero]
    congr 2
    rw [← sum_selected P (fun e h => if L.redTag ⟨e,h⟩ = i then L.change c Subtype.val x ⟨e,h⟩ else 0)]
    apply sum_congr rfl
    intro e _
    by_cases h : P e <;> simp [r,selectEdge,extendShare,CutBank.change,h]
  · intro i
    rw [physical_blue_mass G c L.vertices label _ base conn hf r b hr hb]
    unfold CutBank.blueMass CutBank.blueLoad shift
    simp only [zero]
    congr 2
    rw [← sum_selected P (fun e h => if L.blueTag ⟨e,h⟩ = i then -L.change c Subtype.val x ⟨e,h⟩ else 0)]
    apply sum_congr rfl
    intro e _
    by_cases h : P e <;> simp [b,selectEdge,extendShare,CutBank.change,h]

private theorem dominance_double {s : ℕ} (x : Fin s → ℝ) (a : Fin s) :
    dominance (fun i => 2 * x i) a = 2 * dominance x a := by
  simp only [dominance,← mul_sum]
  ring

/-- In particular the two scalar equations tested by the rank proof
use exactly half the measured doubled-island dominance, at every share
vector. The sign on the blue row is included in the bank coefficient. -/
theorem labeled_dominance
    (unit : ∀ e : {j // P j}, c e.val ≤ 1)
    (fixed : ∀ e, 0 < stub G c L.vertices e → ¬ P e → label e true = label e false)
    (zero : ∀ e, label e false = L.zeroLabel e)
    (red : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val true = .inl (L.redTag e))
    (blue : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val false = .inr (L.blueTag e))
    (x : {j // P j} → ℝ) :
    let J := physicalIsland G L.vertices label base conn
    let C := shareCap G c L.vertices label (fun e => decide (P e)) (extendShare (selectEdge P) x)
    let bank := L.bank c Subtype.val
    dominance (fun i => J.rootMass C (.inl i)) L.redOwner =
        2 * ((bank.redBase : ℝ) + dot (raw bank true) x) ∧
      dominance (fun j => J.rootMass C (.inr j)) L.blueOwner =
        2 * ((bank.blueBase : ℝ) + dot (raw bank false) x) := by
  obtain ⟨r,b⟩ := labeled_root_masses c P L label base conn fixed zero red blue x
  dsimp only at r b ⊢
  simp only [r,b,dominance_double,L.red_row c _ unit,L.blue_row c _ unit,and_self]

end Multiflow.DoubleClique.Island.SignedRows
