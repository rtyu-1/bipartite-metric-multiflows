import Multiflow.Optimization.Pricing.DoubleCliqueBoundedReduction
import Multiflow.Existence.Reductions.DoubleCliqueCoreConnectivity
import Multiflow.Existence.Splitting.DoubleCliqueLoopReduction
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCleanupScan

/-! Positive front end for the four-valent recursion. Remove direct edges and
zero records before testing loops or ordinary connectivity. Suppressing a
loop site or separating ordinary components gives strictly fewer vertices.
Only the final cleaned component is passed to the supplied solver. -/
namespace Multiflow.DoubleClique.Island.Cleanup
open NoSleeves CutParity PrunedEdges
open Multiflow.DegreeFour (Reach)
open private LoopReduction.pinned_effective from Multiflow.Existence.Splitting.DoubleCliqueLoopReduction
open private CorePartition.closed CorePartition.side_iff CorePartition.partition CorePartition.price
  from Multiflow.Existence.Reductions.DoubleCliqueCoreConnectivity

variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

abbrev Smaller (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) :=
  ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
    ordinaryMass H d ≤ ordinaryMass G c → H.nV < G.nV → GridOpt H d k

/-- A loop leaves zero or two nonloop arms at its ordinary vertex.
Suppress the vertex, and lift the given child's solution. -/
theorem loop (hk : 0 < k) (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (norm : UnitFour G c) (smaller : Smaller G c k) (v : Fin G.nV) (ord : Ordinary G v)
    (live : ∃ e, 0 < c e ∧ G.edge e = (v,v)) : GridOpt G c k := by
  obtain ⟨r,small,⟨D⟩⟩ := LoopReduction.rows_of_loop c v norm ord t live
  have hn := D.unitFour (fun j => (LoopReduction.effective_le c v j).trans (norm.1 j))
    (fun u ne uord => (LoopReduction.degree_other c v ne).trans (norm.2 u uord))
  obtain ⟨S,opt,gr⟩ := smaller D.network D.capacity hn
    (D.ordinaryMass_le.trans (LoopReduction.mass_le c v)) D.fewer_vertices
  obtain ⟨F,g,nn,cap,attains⟩ := dual D.network (fun e => (D.capacity e : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value F = pinnedCost D.capacity g at attains
  obtain ⟨f,eq⟩ := D.lossless_extension g small t
  apply D.expansion.gridOpt hk c D.capacity (fun j => (D.capacity_account j).trans
    (LoopReduction.effective_le c v j)) S opt.1 gr _ (pinned_admissible f.val f.property)
  change pinnedCost c f ≤ _
  rw [← LoopReduction.pinned_effective (v := v),eq]
  exact attains.ge.trans (opt.2 F ⟨nn,cap⟩)

/-- Concatenate the stocks from the two closed sides and paste their duals. -/
theorem separate (hk : 0 < k) (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (norm : UnitFour G c) (nd : NoDirect c) (smaller : Smaller G c k) (col : Fin G.nV → Bool)
    (mono : ∀ e, 0 < c e → IsOrdinaryEdge G e → col (G.edge e).1 = col (G.edge e).2)
    (both : ∀ b, ∃ v, Ordinary G v ∧ col v ≠ b) : GridOpt G c k := by
  classical
  have atSide (b : Bool) : GridOpt G ((CorePartition.side t col b).mask c) k := by
    let S := CorePartition.side t col b
    obtain ⟨v,ord,diff⟩ := both b
    have less : S.network.nV < G.nV := S.fewer (u:=v) (by simpa [S,CorePartition.side_iff,ord] using diff)
    exact S.grid_mask hk c (dual _) (smaller S.network (S.mask c)
      (S.normal c norm (CorePartition.closed t col b nd mono)) (S.mass_le c) less)
  choose F opt gr using atSide
  have certificate (b : Bool) : ∃ g : Pinned G,
      value (F b) = pinnedCost ((CorePartition.side t col b).mask c) g := by
    let d := (CorePartition.side t col b).mask c
    obtain ⟨J,g,nn,cap,eq⟩ := dual G (fun e => (d e : ℝ)) (fun _ => Nat.cast_nonneg _)
    change value J = pinnedCost d g at eq
    exact ⟨g,le_antisymm (weakDuality (pinned_admissible g.val g.property) (opt b).1)
      (eq.symm.le.trans ((opt b).2 J ⟨nn,cap⟩))⟩
  choose g priceEq using certificate
  have price : value (F false ++ F true) = pinnedCost c (CorePartition.paste col g) := by
    rw [CorePartition.price t col nd mono,←priceEq false,←priceEq true]
    simp [value]
  refine ⟨F false ++ F true,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim ((opt false).1.1 z) ((opt true).1.1 z)
  · intro e
    have parts := CorePartition.partition t col nd mono e
    simpa [load,←Nat.cast_add,parts] using add_le_add ((opt false).1.2 e) ((opt true).1.2 e)
  · intro J valid
    exact (weakDuality (pinned_admissible (CorePartition.paste col g).val
      (CorePartition.paste col g).property) valid).trans_eq price.symm
  · intro z hz
    exact (List.mem_append.mp hz).elim (gr false z) (gr true z)

private theorem positive (hk : 0 < k) (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (norm : UnitFour G c) (one : ∀ e, c e = 1) (nd : NoDirect c) (smaller : Smaller G c k)
    (clean : PhysicalForks.Loopless G c → Connected c → GridOpt G c k) : GridOpt G c k := by
  have live (e) : 0 < c e := by simp [one]
  cases CleanupScan.scan G c live with
  | ready ll conn => exact clean ll conn
  | separate base outside ob ox away =>
    obtain ⟨mono,both⟩ := CleanupScan.separates G base outside ob ox away
    exact separate hk t dual norm nd smaller (CleanupScan.side G base) (fun e _ => mono e) both
  | loop e same =>
    let v := (G.edge e).1
    have eq : G.edge e = (v,v) := Prod.ext rfl same.symm
    have ord : Ordinary G v := by
      intro s hs
      exact (live e).ne' (nd e s s (Or.inl (hs ▸ eq)))
    exact loop hk t dual norm smaller v ord ⟨e,live e,eq⟩

/-- Callback executed only on cleaned components within the input's bounds. -/
abbrev Clean (n m k w s : ℕ) :=
  ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d → (∀ e, d e = 1) →
    PhysicalForks.Loopless H d → NoDirect d → Connected d →
    ordinaryMass H d ≤ w → H.nV ≤ s → GridOpt H d k

/-- Cut direct terminal edges, prune inactive edge records, and recurse on
smaller loop contractions or smaller components. Preprocessing never
increases the ordinary mass or the vertex count of the clean callback. -/
theorem solve (hk : 0 < k) (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H)
    {w s : ℕ} (clean : Clean n m k w s) (G : Network n m) (c : Fin G.nE → ℕ)
    (norm : UnitFour G c) (mass : ordinaryMass G c ≤ w) (vertices : G.nV ≤ s) : GridOpt G c k := by
  classical
  induction h : G.nV using Nat.strong_induction_on generalizing G with
  | h sz ih =>
    let d := residual G c
    let U := PrunedEdges.net G d
    let b := PrunedEdges.cap G d
    have nor : UnitFour G d := ⟨fun e => by
        by_cases h : e ∈ directEdges G <;> simp [d,residual,h,norm.1],
      fun v hv => (residual_degree G c hv).trans (norm.2 v hv)⟩
    have aunit (e : Fin U.nE) : b e = 1 := by
      have p := PrunedEdges.original_pos G d e
      have le := nor.1 (PrunedEdges.original G d e)
      change d _ = 1
      omega
    have norU : UnitFour U b := ⟨fun e => (aunit e).le,fun v hv =>
      (PrunedEdges.degree_eq G d v).trans (nor.2 v hv)⟩
    have nod : NoDirect b := fun e x y eq => residual_noDirect G c _ x y eq
    have mU : ordinaryMass U b ≤ w :=
      (pruned_ordinaryMass G d).le.trans (residual_ordinaryMass (G:=G) (c:=c)).le |>.trans mass
    apply residual_gridOpt G c (dual _)
    apply PrunedEdges.gridOpt_project G d
    apply positive hk t dual norU aunit nod
    · intro H caps hnorm small less
      exact ih H.nV (by simpa [←h] using less) H caps hnorm (small.trans mU)
        (less.le.trans vertices) rfl
    · intro ll conn
      exact clean U b norU aunit ll nod conn mU vertices

/-- Numerical adapter for the arbitrary-capacity driver's unit-four input.
The finite route-count list decodes to the very grid stock constructed above. -/
noncomputable def unitSolver (hk : 0 < k) (t : Terminal n m)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (clean : ∀ w s, Clean n m k w s) : BoundedReduction.UnitSolver n m k :=
  fun G c norm =>
    let ans := solve hk t dual (clean (ordinaryMass G c) G.nV) G c norm le_rfl le_rfl
    ⟨BoundedReduction.readGrid k ans.choose,
      (BoundedReduction.readGrid_spec hk _ ans.choose_spec.2).symm ▸ ans.choose_spec.1⟩

end Multiflow.DoubleClique.Island.Cleanup
