import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring

/-! Edge-disjoint paths from the two odd vertices to any specified site.
Remove a simple path from the first odd vertex to the site. The second
path exists because parity forbids a residual shore separating its ends. -/
namespace Multiflow.DoubleClique.Island.TwoFan
noncomputable section
open scoped Classical
open Finset Sewing
open Multiflow.DegreeFour (Reach)
variable {n m : ℕ} {G : Network n m}

private def mark (C : Finset (Fin G.nV)) (x : Fin G.nV) : ℕ := if x ∈ C then 1 else 0

private def boundary (G : Network n m) (C : Finset (Fin G.nV)) (e : Fin G.nE) : ℕ :=
  if (G.edge e).1 ∈ C ↔ (G.edge e).2 ∈ C then 0 else 1

private theorem endpoint_mod (C : Finset (Fin G.nV)) (e : Fin G.nE) :
    boundary G C e % 2 = (mark (G := G) C (G.edge e).1 + mark (G := G) C (G.edge e).2) % 2 := by
  by_cases a : (G.edge e).1 ∈ C <;> by_cases b : (G.edge e).2 ∈ C <;> simp [mark,boundary,a,b]

private theorem sum_mod {α : Type} {s : Finset α} (f g : α → ℕ)
    (h : ∀ a ∈ s, f a % 2 = g a % 2) : (∑ a ∈ s, f a) % 2 = (∑ a ∈ s, g a) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s off ih =>
    rw [sum_insert off,sum_insert off,Nat.add_mod,Nat.add_mod (g a),h a (mem_insert_self _ _),
      ih (fun b hb => h b (mem_insert_of_mem hb))]

private theorem cut_mod (G : Network n m) (allowed : Fin G.nE → Prop) [DecidablePred allowed]
    (u v : Fin G.nV) (noLoop : ∀ e, allowed e → (G.edge e).1 ≠ (G.edge e).2)
    (parity : ∀ z, (Finset.univ.filter (fun e => allowed e ∧ ((G.edge e).1 = z ∨ (G.edge e).2 = z))).card % 2 =
      ((if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2)
    (C : Finset (Fin G.nV)) :
    (∑ e, if allowed e then boundary G C e else 0) % 2 =
      (mark (G := G) C u + mark (G := G) C v) % 2 := by
  let deg (z : Fin G.nV) := (Finset.univ.filter (fun e => allowed e ∧ ((G.edge e).1 = z ∨ (G.edge e).2 = z))).card
  have price : (∑ z ∈ C, deg z) =
      ∑ e, if allowed e then mark (G := G) C (G.edge e).1 + mark (G := G) C (G.edge e).2 else 0 := by
    simp only [deg,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    by_cases live : allowed e
    · rw [if_pos live]
      have step (z : Fin G.nV) : (if allowed e ∧ ((G.edge e).1 = z ∨ (G.edge e).2 = z) then 1 else 0 : ℕ) =
          (if (G.edge e).1 = z then 1 else 0) + (if (G.edge e).2 = z then 1 else 0) := by
        have ne := noLoop e live
        by_cases first : (G.edge e).1 = z <;> by_cases last : (G.edge e).2 = z <;> simp_all
      simp only [step,sum_add_distrib]
      simp [mark]
    · simp [live]
  calc
    _ = (∑ e, if allowed e then mark (G := G) C (G.edge e).1 + mark (G := G) C (G.edge e).2 else 0) % 2 := by
      apply sum_mod
      intro e _
      by_cases he : allowed e
      · simpa only [if_pos he] using endpoint_mod (G := G) C e
      · simp [he]
    _ = (∑ z ∈ C, deg z) % 2 := by rw [price]
    _ = (∑ z ∈ C, ((if z = u then 1 else 0) + (if z = v then 1 else 0))) % 2 :=
      sum_mod _ _ (fun z _ => parity z)
    _ = _ := by simp [mark,sum_add_distrib]

private theorem walk_mod (C : Finset (Fin G.nV)) {a b : Fin G.nV}
    (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo a xs b) :
    (xs.map (fun z => boundary G C z.1)).sum % 2 = (mark (G := G) C a + mark (G := G) C b) % 2 := by
  induction xs generalizing a with
  | nil =>
    change a = b at walk
    subst a
    simp only [List.map_nil,List.sum_nil]
    omega
  | cons z xs ih =>
    obtain ⟨edge,tail⟩ := walk
    have last := ih tail
    have first := endpoint_mod (G := G) C z.1
    simp only [List.map_cons,List.sum_cons]
    rcases edge with h|h <;> rw [h] at first <;> dsimp only at first <;> omega

/-- All endpoints and both step lists are vertices and edge IDs of the
original network. Parallel edges are never identified. -/
theorem of_two_odd (G : Network n m) (allowed : Fin G.nE → Prop) [DecidablePred allowed]
    (u v w : Fin G.nV)
    (path : ∃ xs, G.WalksTo u xs w ∧ ∀ e ∈ xs.map Prod.fst, allowed e)
    (loopless : ∀ e, allowed e → (G.edge e).1 ≠ (G.edge e).2)
    (parity : ∀ z, (Finset.univ.filter (fun e => allowed e ∧ ((G.edge e).1 = z ∨ (G.edge e).2 = z))).card % 2 =
      ((if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2) :
    ∃ xs ys, G.WalksTo u xs w ∧ G.WalksTo v ys w ∧
      (∀ e ∈ xs.map Prod.fst, allowed e) ∧ (∀ e ∈ ys.map Prod.fst, allowed e) ∧
      (∀ e ∈ xs.map Prod.fst, e ∉ ys.map Prod.fst) ∧
      (xs.map Prod.fst).Nodup ∧ (ys.map Prod.fst).Nodup := by
  obtain ⟨xs,path,live⟩ := path
  obtain ⟨L,first,simple,sub⟩ := erase_walk xs path
  let ids := L.map Prod.fst
  have allowedL (e) (he : e ∈ ids) := live e ((sub.map Prod.fst).subset he)
  have nd : ids.Nodup := edges_nodup _ first simple
  let rem (e : Fin G.nE) := allowed e ∧ e ∉ ids
  let comp := Reach G.edge rem v
  have reach : comp w := by
    by_contra gone
    let C := Finset.univ.filter comp
    have mem (z) : z ∈ C ↔ comp z := by simp [C]
    have vin : v ∈ C := (mem _).mpr (.refl _)
    have wout : w ∉ C := fun h => gone ((mem _).mp h)
    have stays (e : Fin G.nE) (he : rem e) : boundary G C e = 0 := by
      have edge : Reach G.edge rem (G.edge e).1 (G.edge e).2 := .edge _ he
      exact if_pos ⟨fun h => (mem _).mpr (((mem _).mp h).trans edge),
        fun h => (mem _).mpr (((mem _).mp h).trans edge.symm)⟩
    have select (e : Fin G.nE) : (if allowed e then boundary G C e else 0) =
        (if e ∈ ids.toFinset then boundary G C e else 0) := by
      by_cases he : e ∈ ids
      · simp [he,allowedL _ he]
      · by_cases ae : allowed e
        · simp [he,ae,stays e ⟨ae,he⟩]
        · simp [he,ae]
    have filter : (Finset.univ.filter (fun e => e ∈ ids.toFinset)) = ids.toFinset := by ext; simp
    have count : (∑ e, if allowed e then boundary G C e else 0) = (L.map fun z => boundary G C z.1).sum := by
      simp_rw [select]
      rw [← sum_filter,filter,List.sum_toFinset _ nd]
      simp [ids,List.map_map,Function.comp_def]
    have a := cut_mod G allowed u v loopless parity C
    have b := walk_mod C L first
    rw [count] at a
    have vu : mark (G := G) C v = 1 := if_pos vin
    have wu : mark (G := G) C w = 0 := if_neg wout
    omega
  obtain ⟨ys,hys,free⟩ := FourValent.to_walk reach
  obtain ⟨R,last,ns,rsub⟩ := erase_walk ys hys
  have remain e (he : e ∈ R.map Prod.fst) := free e ((rsub.map Prod.fst).subset he)
  exact ⟨L,R,first,last,allowedL,fun e he => (remain e he).1,
    fun e he hr => (remain e hr).2 he,nd,edges_nodup _ last ns⟩

end
end Multiflow.DoubleClique.Island.TwoFan
