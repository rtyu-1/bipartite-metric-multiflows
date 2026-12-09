import Multiflow.Existence.Reassembly.DoubleCliquePhysicalShares
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalIsland

/-! Compute the physical root masses at arbitrary sleeve shares, including
their directional change on every individual copy of an original edge. -/
namespace Multiflow.DoubleClique.CutParity

open Finset Island
variable {n m p q : ℕ} (G : Network n m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV))
  (label : Fin G.nE → Bool → Terminal p q) (sleeve : Fin G.nE → Bool)
  (base : ↥U) (conn : ∀ v : ↥U, ∃ xs, G.WalksTo base.val xs v.val ∧ ∀ w ∈ xs.map Prod.snd, w ∈ U)

noncomputable def armShare (x : Fin G.nE → ℝ) (e : Fin G.nE) (color : Bool) : ℝ :=
  let w : ℝ := stub G c U e
  if sleeve e then (if color then 2*w*x e else 2*w*(1-x e)) else w

theorem rootMass_at_shares (x : Fin G.nE → ℝ) (t : Terminal p q) :
    (physicalIsland G U label base conn).rootMass (shareCap G c U label sleeve x) t =
      ∑ e, ∑ b : Bool, if label e b = t then armShare G c U sleeve x e b else 0 := by
  classical
  let term (k : Fin (localNetwork G U label).nE) :=
    if physicalStub G U label k = some t then shareCap G c U label sleeve x k else 0
  change (∑ k, term k) = _
  apply ((copyNumber G).sum_comp term).symm.trans
  apply (Fintype.sum_prod_type _).trans
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro b _
  unfold term
  rw [shareCap_copy]
  by_cases hu : (G.edge e).1 ∈ U <;> by_cases hv : (G.edge e).2 ∈ U <;>
    simp [physicalStub,localCap,armShare,stub,hu,hv]

/-- Only a selected sleeve changes a root mass. Its two contributions
have opposite signs and retain their separate root assignments. -/
theorem rootMass_change (x z : Fin G.nE → ℝ) (t : Terminal p q) :
    let J := physicalIsland G U label base conn
    J.rootMass (shareCap G c U label sleeve (fun e => x e + z e)) t -
        J.rootMass (shareCap G c U label sleeve x) t =
      ∑ e, if sleeve e then 2 * (stub G c U e : ℝ) *
        ((if label e true = t then z e else 0) - (if label e false = t then z e else 0)) else 0 := by
  dsimp only
  rw [rootMass_at_shares,rootMass_at_shares,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  cases s : sleeve e <;> by_cases a : label e true = t <;> by_cases b : label e false = t <;>
    simp [Fintype.sum_bool,armShare,s,a,b] <;> ring

/-- At zero red share each physical stub is charged twice to its blue-copy
label. Both copies of an unsplit terminal arm have the same label. -/
theorem rootMass_zero (fixed : ∀ e, 0 < stub G c U e → sleeve e = false → label e true = label e false)
    (t : Terminal p q) :
    (physicalIsland G U label base conn).rootMass (shareCap G c U label sleeve (fun _ => 0)) t =
      2 * (rootLoad G c U (fun e => label e false) t : ℝ) := by
  rw [rootMass_at_shares]
  unfold rootLoad
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases hp : 0 < stub G c U e
  swap
  · simp [Fintype.sum_bool,armShare,Nat.eq_zero_of_not_pos hp]
  cases s : sleeve e with
  | false =>
    by_cases h : label e false = t <;> simp [Fintype.sum_bool,armShare,s,fixed e hp s,h] <;> ring
  | true =>
    by_cases h : label e false = t <;> simp [Fintype.sum_bool,armShare,s,h]

theorem physical_red_mass (fixed : ∀ e, 0 < stub G c U e → sleeve e = false → label e true = label e false)
    (red : Fin G.nE → Fin p) (blue : Fin G.nE → Fin q)
    (r : ∀ e, 0 < stub G c U e → sleeve e = true → label e true = .inl (red e))
    (b : ∀ e, 0 < stub G c U e → sleeve e = true → label e false = .inr (blue e))
    (x : Fin G.nE → ℝ) (i : Fin p) :
    (physicalIsland G U label base conn).rootMass (shareCap G c U label sleeve x) (.inl i) =
      2 * shift (fun j => rootLoad G c U (fun e => label e false) (.inl j))
        red (fun e => if sleeve e then (stub G c U e : ℝ) * x e else 0) i := by
  have h := rootMass_change G c U label sleeve base conn (fun _ => 0) x (.inl i)
  simp only [zero_add,rootMass_zero G c U label sleeve base conn fixed] at h
  unfold shift
  rw [mul_add,mul_sum]
  apply (sub_eq_iff_eq_add.mp h).trans
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro e _
  by_cases hp : 0 < stub G c U e
  swap
  · simp [Nat.eq_zero_of_not_pos hp]
  cases s : sleeve e with
  | false => simp [s]
  | true => by_cases eq : red e = i <;> simp [s,r e hp s,b e hp s,eq,mul_assoc]

theorem physical_blue_mass (fixed : ∀ e, 0 < stub G c U e → sleeve e = false → label e true = label e false)
    (red : Fin G.nE → Fin p) (blue : Fin G.nE → Fin q)
    (r : ∀ e, 0 < stub G c U e → sleeve e = true → label e true = .inl (red e))
    (b : ∀ e, 0 < stub G c U e → sleeve e = true → label e false = .inr (blue e))
    (x : Fin G.nE → ℝ) (i : Fin q) :
    (physicalIsland G U label base conn).rootMass (shareCap G c U label sleeve x) (.inr i) =
      2 * shift (fun j => rootLoad G c U (fun e => label e false) (.inr j))
        blue (fun e => if sleeve e then -((stub G c U e : ℝ) * x e) else 0) i := by
  have h := rootMass_change G c U label sleeve base conn (fun _ => 0) x (.inr i)
  simp only [zero_add,rootMass_zero G c U label sleeve base conn fixed] at h
  unfold shift
  rw [mul_add,mul_sum]
  apply (sub_eq_iff_eq_add.mp h).trans
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro e _
  by_cases hp : 0 < stub G c U e
  swap
  · simp [Nat.eq_zero_of_not_pos hp]
  cases s : sleeve e with
  | false => simp [s]
  | true => by_cases eq : blue e = i <;> simp [s,r e hp s,b e hp s,eq,mul_assoc]

end Multiflow.DoubleClique.CutParity
