import Multiflow.Existence.InternalEdges.DoubleCliqueCutActive
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLabeledCut

/-! The original red and blue signed rows are precisely the derivatives
of the measured dominance in the doubled test network. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset CutParity

private theorem mass_sub {p q : ℕ} {H : Network p q} (J : LocalIsland H)
    (x y : Fin H.nE → ℝ) (t : Terminal p q) :
    J.rootMass (fun e => x e - y e) t = J.rootMass x t - J.rootMass y t := by
  unfold LocalIsland.rootMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : J.stub e = some t <;> simp [h]

private theorem dominance_sub {k : ℕ} (x y : Fin k → ℝ) (a : Fin k) :
    dominance (fun i => x i - y i) a = dominance x a - dominance y a := by
  simp only [dominance,sum_sub_distrib]
  ring

private theorem change_eq_sub {E} [Fintype E] (N : TestNetwork E) (z : E → ℝ) :
    N.change z = fun d => N.capacity z d - N.capacity (fun _ => 0) d := by
  funext d
  simp [TestNetwork.change,TestNetwork.capacity,affineAmount]

variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)
  (P : Fin G.nE → Prop) [DecidablePred P]
  (L : CutBank G {e // P e}) (label : Fin G.nE → Bool → Terminal L.p L.q)
  (base : ↥L.vertices) (conn : ∀ v : ↥L.vertices, ∃ xs, G.WalksTo base.val xs v.val ∧
    ∀ w ∈ xs.map Prod.snd, w ∈ L.vertices)

theorem labeled_direction (site : Site L.p L.q) (unit : ∀ e : {j // P j}, c e.val ≤ 1)
    (fixed : ∀ e, 0 < stub G c L.vertices e → ¬ P e → label e true = label e false)
    (zero : ∀ e, label e false = L.zeroLabel e)
    (red : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val true = .inl (L.redTag e))
    (blue : ∀ e : {j // P j}, 0 < stub G c L.vertices e.val → label e.val false = .inr (L.blueTag e))
    (z : {j // P j} → ℝ) :
    let J := physicalIsland G L.vertices label base conn
    let N := cutTest G c L.vertices label (fun e => decide (P e)) (selectEdge P) J site
    let bank := L.bank c Subtype.val
    dominance (fun i => J.rootMass (N.change z) (.inl i)) L.redOwner = 2 * dot (raw bank true) z ∧
      dominance (fun j => J.rootMass (N.change z) (.inr j)) L.blueOwner = 2 * dot (raw bank false) z := by
  let J := physicalIsland G L.vertices label base conn
  let N := cutTest G c L.vertices label (fun e => decide (P e)) (selectEdge P) J site
  let C (x : {j // P j} → ℝ) := shareCap G c L.vertices label (fun e => decide (P e))
    (extendShare (selectEdge P) x)
  have cap (x : {j // P j} → ℝ) : N.capacity x = C x := by
    funext d
    exact pull_amount (selectEdge P) _ _ x
  have dc : N.change z = fun d => C z d - C (fun _ => 0) d := by
    rw [change_eq_sub,cap,cap]
    rfl
  obtain ⟨rz,bz⟩ := labeled_dominance c P L label base conn unit fixed zero red blue z
  obtain ⟨r0,b0⟩ := labeled_dominance c P L label base conn unit fixed zero red blue (fun _ => 0)
  change dominance (fun i => J.rootMass (N.change z) (.inl i)) _ = _ ∧
    dominance (fun j => J.rootMass (N.change z) (.inr j)) _ = _
  rw [dc]
  simp only [mass_sub,dominance_sub]
  change dominance (fun i => J.rootMass (C z) (.inl i)) _ = _ at rz
  change dominance (fun i => J.rootMass (C z) (.inr i)) _ = _ at bz
  change dominance (fun i => J.rootMass (C (fun _ => 0)) (.inl i)) _ = _ at r0
  change dominance (fun i => J.rootMass (C (fun _ => 0)) (.inr i)) _ = _ at b0
  rw [rz,bz,r0,b0]
  simp only [dot,mul_zero,sum_const_zero,add_zero,mul_add,add_sub_cancel_left,and_self]

end Multiflow.DoubleClique.Island.SignedRows
