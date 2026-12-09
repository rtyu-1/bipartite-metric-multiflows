import Multiflow.Results.Unweighted.DoubleCliqueHiraiExtended
import Multiflow.Existence.InternalEdges.DoubleCliqueCutParity

/-! Parity of extended potentials and the integral forward SPUP coefficient
when the newly positive link has two legs. -/
namespace Multiflow.DoubleClique.CutParity
variable {n m : ℕ} {G : Network n m}

/-- Integer physical edge lengths whose parities encode a cut of ordinary
vertices have even total cost on every inner-Eulerian supply. -/
theorem even_price_of_cut (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (odd : Fin G.nV → Bool) (free : ∀ t, odd (G.terminal t) = false)
    (d : Fin G.nE → ℕ)
    (parity : ∀ e, d e % 2 = if odd (G.edge e).1 = odd (G.edge e).2 then 0 else 1) :
    ∃ z : ℕ, (∑ e, d e * c e) = 2 * z := by
  classical
  let U := Finset.univ.filter (fun v => odd v = true)
  have ordinary : ∀ v ∈ U, ∀ t, v ≠ G.terminal t := by
    intro v hv t eq
    subst v
    have both := (Finset.mem_filter.mp hv).2
    rw [free t] at both
    contradiction
  obtain ⟨k,hk⟩ := even_cut G c U eu ordinary
  have edge (e : Fin G.nE) :
      d e * c e = 2 * ((d e / 2) * c e) + stub G c U e := by
    have he := parity e
    have replace : d e = 2 * (d e / 2) + (if odd (G.edge e).1 = odd (G.edge e).2 then 0 else 1) := by omega
    have eq := congrArg (· * c e) replace
    change d e * _ = (2 * (d e / 2) + _) * _ at eq
    rw [Nat.add_mul,Nat.mul_assoc] at eq
    cases hl : odd (G.edge e).1 <;> cases hr : odd (G.edge e).2 <;>
      simpa [stub,U,hl,hr] using eq
  refine ⟨(∑ e, d e / 2 * c e) + k,?_⟩
  simp_rw [edge]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  change _ + cut G c U = _
  rw [hk]
  omega

end Multiflow.DoubleClique.CutParity

namespace Multiflow.DoubleClique.HiraiExtended
open private adjacent reaches_origin from Multiflow.Results.Unweighted.DoubleCliqueHiraiExtended
open private HiraiRegions.adjacent from Multiflow.Results.Unweighted.DoubleCliqueHiraiRegions
open private HiraiGeometry.incident from Multiflow.Results.Unweighted.DoubleCliqueHiraiGeometry
variable {n m : ℕ}

def oddSide : Node n m → Bool
  | .r .. | .p .. | .qAD .. => true
  | _ => false

private theorem step_flip {u v : Node n m} (h : (graph n m).Adj u v) : oddSide u = !(oddSide v) := by
  cases u <;> cases v <;>
    simp_all [oddSide,graph,adjacent,hard,smooth,HiraiRegions.graph,HiraiRegions.adjacent,
      HiraiGeometry.graph,HiraiGeometry.incident]

private theorem pin_even {s : Terminal n m} {u : Node n m} (pin : region s u) : oddSide u = false := by
  cases u <;> simp_all [region,HiraiRegions.region,hard,smooth,oddSide]

private theorem walk_parity {u v : Node n m} (w : (graph n m).Walk u v) :
    w.length % 2 = if oddSide u = oddSide v then 0 else 1 := by
  induction w with
  | nil => simp
  | @cons u v z leg w ih =>
    have flip := step_flip leg
    cases a : oddSide u <;> cases b : oddSide v <;> cases d : oddSide z <;>
      simp_all only [Bool.not_false,Bool.not_true,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,
        SimpleGraph.Walk.length_cons] <;> omega

theorem distance_parity (hn : 0<n) (hm : 0<m) (u v : Node n m) :
    (graph n m).dist u v % 2 = if oddSide u = oddSide v then 0 else 1 := by
  have connected := (reaches_origin hn hm u).trans (reaches_origin hn hm v).symm
  obtain ⟨w,hw⟩ := connected.exists_walk_length_eq_dist
  simpa [hw] using walk_parity w

variable {G : Network n m}

/-- All terminal-region labels have even parity; handshaking on the odd
fibre therefore applies even when the true terminals have odd capacity degree. -/
theorem price_even (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (ρ : Fin G.nV → Node n m) (pin : ∀ t, region t (ρ (G.terminal t))) :
    ∃ z : ℕ, dualCost G c (legLength G ρ) = 2 * (z : ℝ) := by
  let d (e : Fin G.nE) := (graph n m).dist (ρ (G.edge e).1) (ρ (G.edge e).2)
  obtain ⟨z,eq⟩ := CutParity.even_price_of_cut c eu (oddSide ∘ ρ) (fun t => pin_even (pin t))
      d (fun e => distance_parity hn hm _ _)
  refine ⟨z,?_⟩
  dsimp only [dualCost,legLength]
  exact_mod_cast eq

/-- The actual affine cost after subtracting a real amount from one
physical link. -/
noncomputable def shavedCost (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m) (link : Fin G.nE)
    (amount : ℝ) := ∑ e, legLength G ρ e * ((c e : ℝ) - if e=link then amount else 0)

theorem shavedCost_eq (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m) (e : Fin G.nE) (α : ℝ) :
    shavedCost c ρ e α = dualCost G c (legLength G ρ) - legLength G ρ e * α := by
  simp [shavedCost,dualCost,mul_sub,Finset.sum_sub_distrib,mul_ite]

/-- At an actual intersection of the two affine costs, an interior
two-leg change has coefficient exactly one. A one-leg change cannot
produce an interior intersection. -/
theorem critical_short_link (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (ρ σ : Fin G.nV → Node n m) (pr : ∀ t, region t (ρ (G.terminal t)))
    (ps : ∀ t, region t (σ (G.terminal t))) (e : Fin G.nE) {α : ℝ}
    (pos : 0<α) (small : α<2) (old : legLength G ρ e=0)
    (critical : shavedCost c ρ e α = shavedCost c σ e α) :
    legLength G σ e ≠ 1 ∧ (legLength G σ e = 2 → α=1) := by
  obtain ⟨x,hx⟩ := price_even hn hm c eu ρ pr
  obtain ⟨y,hy⟩ := price_even hn hm c eu σ ps
  simp only [shavedCost_eq,old,zero_mul,sub_zero,hx,hy] at critical
  constructor
  · intro one
    rw [one,one_mul] at critical
    have lt : x<y := by exact_mod_cast (by linarith : (x:ℝ)<y)
    have off : (x:ℝ)+1 ≤ y := by exact_mod_cast lt
    linarith
  · intro two
    rw [two] at critical
    have lt : x<y := by exact_mod_cast (by linarith : (x:ℝ)<y)
    have h2 : y < x+2 := by exact_mod_cast (by linarith : (y:ℝ)<x+2)
    have eq : y = x+1 := by omega
    have cast : (y:ℝ) = x+1 := by exact_mod_cast eq
    linarith

end Multiflow.DoubleClique.HiraiExtended
