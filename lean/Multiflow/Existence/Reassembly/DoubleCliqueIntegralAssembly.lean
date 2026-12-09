import Multiflow.Model.Duality.DoubleCliqueRealOptimum

/-! The real sewing construction preserves any path-weight grid when
every physical transfer follows its chosen mate with probability one. -/
namespace Multiflow.DoubleClique.RealSewing

open Sewing
open private root_equation branch leaf extend from Multiflow.Existence.Reassembly.DoubleCliqueRealSewing
open private bank journey packet from Multiflow.Model.Duality.DoubleCliqueRealOptimum

variable {n m : ℕ} {G : Network n m} {I J : Type} {A : I → Type}
  [∀ i, Fintype (A i)] (S : System G I A)

theorem toRoot_unit (det : ∀ i a, S.prob i a = 1) (i : I) :
    ∀ z ∈ toRoot S i, z.1 = 1 := by
  rw [root_equation]
  intro z hz
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
  unfold branch at ha
  cases hs : S.step i a with
  | terminal p len =>
    simp [hs] at ha
    subst z
    exact det i a
  | sleeve j p same pos len =>
    simp only [hs] at ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    have lower : S.distance j < S.distance i := by omega
    simp [det,toRoot_unit det j q hq]
termination_by S.distance i

theorem sew_unit (det : ∀ i a, S.prob i a = 1) (i j : I)
    (mid : Walk G (S.gate i) (S.gate j)) (L : ℕ) (tight : S.distance i + mid.price S.length + S.distance j = L)
    (z) (hz : z ∈ sew S i j mid L tight) : z.1 = 1 := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tail
  simp [toRoot_unit S det i p hp,toRoot_unit S det j q hq]

theorem routeStock_grid {k : ℕ} (D : Dist (Journey G))
    (grid : ∀ z ∈ D, ∃ u : ℕ, (k : ℝ) * z.1 = u) : OnGrid k (routeStock D) := by
  induction D with
  | nil => simp [routeStock,OnGrid]
  | cons a D ih =>
    intro z hz
    rcases List.mem_append.mp hz with piece|tail
    · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp piece
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
      simpa [scale,unitStock] using grid a List.mem_cons_self
    · exact ih (fun q h => grid q (.tail _ h)) z tail

namespace Assembly
variable {S} [Fintype I] [DecidableEq I] [Fintype J] {N : ℕ} (P : Assembly S J N)

theorem onGrid_of_unit_branches {k : ℕ} (det : ∀ i a, S.prob i a = 1)
    (grid : ∀ j, ∃ u : ℕ, (k : ℝ) * P.centerWeight j = u) : OnGrid k (routeStock P.journeys) := by
  apply routeStock_grid
  intro z hz
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  obtain ⟨u,eq⟩ := grid j
  exact ⟨u,by rw [sew_unit S det _ _ _ _ _ q hq,mul_one,eq]⟩

theorem gridOpt_of_unit_branches {k : ℕ} (hN : 0 < N) (c : Fin G.nE → ℕ)
    (adm : Admissible G (fun e => (S.length e : ℝ) / N))
    (cap : ∀ e, P.edgeMass e ≤ c e) (full : ∀ e, 0 < S.length e → P.edgeMass e = c e)
    (det : ∀ i a, S.prob i a = 1) (grid : ∀ j, ∃ u : ℕ, (k : ℝ) * P.centerWeight j = u) :
    GridOpt G c k :=
  ⟨_,(P.optimal hN c adm cap full).1,P.onGrid_of_unit_branches det grid⟩

end Assembly
end Multiflow.DoubleClique.RealSewing
