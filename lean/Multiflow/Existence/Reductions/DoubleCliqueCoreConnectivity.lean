import Multiflow.Existence.Reassembly.DoubleCliqueComponentSlice
import Multiflow.Existence.InternalEdges.DoubleCliqueDirectTerminalEdges
import Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring
import Multiflow.Existence.Splitting.DoubleCliquePositiveObstruction

/-! A lexicographically minimal obstruction is connected through its positive
ordinary edges. Two disconnected pieces share only pinned terminals, so their
dual potentials and their grid stocks can be pasted independently. -/
namespace Multiflow.DoubleClique.Island
open CutParity (Ordinary)
open Multiflow.DegreeFour (Reach)
noncomputable section
open scoped Classical
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

private theorem terminal_of_notOrdinary {v : Fin G.nV} (h : ¬ Ordinary G v) :
    ∃ t, v = G.terminal t := by
  unfold Ordinary at h
  push_neg at h
  exact h

theorem residual_ordinaryMass : ordinaryMass G (NoSleeves.residual G c) = ordinaryMass G c := by
  classical
  unfold ordinaryMass
  apply Finset.sum_congr rfl
  intro e _
  by_cases ord : IsOrdinaryEdge G e
  · have outside : e ∉ NoSleeves.directEdges G := by
      intro mem
      obtain ⟨a,b,h⟩ := (Finset.mem_filter.mp mem).2
      exact ord.1 a (congrArg Prod.fst h)
    simp [ord,NoSleeves.residual,outside]
  · simp [ord]

def NormalizedObstruction.withoutDirect (B : NormalizedObstruction n m k)
    (dual : PinnedDuality B.G) : NormalizedObstruction n m k where
  G := B.G
  c := NoSleeves.residual B.G B.c
  normal := ⟨fun e => by
      by_cases h : e ∈ NoSleeves.directEdges B.G <;> simp [NoSleeves.residual,h,B.normal.1],
    fun v hv => (NoSleeves.residual_degree B.G B.c hv).trans (B.normal.2 v hv)⟩
  bad := fun h => B.bad (NoSleeves.residual_gridOpt B.G B.c dual h)
  smaller H d norm lt := B.smaller H d norm (by simpa only [residual_ordinaryMass] using lt)

namespace CorePartition
variable (t : Terminal n m) (col : Fin G.nV → Bool)

def side (b : Bool) : ComponentSlice G where
  vertices := Finset.univ.filter (fun x => ¬ Ordinary G x ∨ col x = b)
  terminals s := by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact Or.inl (fun h => h s rfl)
  base := t

private theorem side_iff (b : Bool) (x : Fin G.nV) :
    x ∈ (side t col b).vertices ↔ ¬ Ordinary G x ∨ col x = b := by simp [side]

def chosen (e : Fin G.nE) : Bool := if Ordinary G (G.edge e).1 then col (G.edge e).1 else col (G.edge e).2

private theorem assigned (nd : NoSleeves.NoDirect c)
    (mono : ∀ e, 0 < c e → IsOrdinaryEdge G e → col (G.edge e).1 = col (G.edge e).2)
    (e : Fin G.nE) (pos : 0 < c e) (b : Bool) :
    (side t col b).keep e ↔ chosen col e = b := by
  unfold ComponentSlice.keep
  simp only [side_iff]
  by_cases h₁ : Ordinary G (G.edge e).1 <;> by_cases h₂ : Ordinary G (G.edge e).2
  · simp [chosen,h₁,h₂,mono e pos ⟨h₁,h₂⟩]
  · simp [chosen,h₁,h₂]
  · simp [chosen,h₁,h₂]
  · obtain ⟨u,hu⟩ := terminal_of_notOrdinary h₁
    obtain ⟨v,hv⟩ := terminal_of_notOrdinary h₂
    exact (Nat.ne_of_gt pos (nd e u v (Or.inl (Prod.ext hu hv)))).elim

private theorem closed (b : Bool) (nd : NoSleeves.NoDirect c)
    (mono : ∀ e, 0 < c e → IsOrdinaryEdge G e → col (G.edge e).1 = col (G.edge e).2)
    (u : (side t col b).Vertex) (ord : Ordinary G u.val) (e : Fin G.nE) (pos : 0 < c e)
    (adj : (G.edge e).1 = u.val ∨ (G.edge e).2 = u.val) : (side t col b).keep e := by
  have color := ((side_iff t col b _).1 u.property).resolve_left (not_not_intro ord)
  apply (assigned t col nd mono e pos b).2
  rcases adj with he|he
  · simp [chosen,he,ord,color]
  · by_cases left : Ordinary G (G.edge e).1
    · have link := mono e pos ⟨left,he ▸ ord⟩
      simp [chosen,left,link,he,color]
    · simp [chosen,left,he,color]

def paste (g : Bool → Pinned G) : Pinned G :=
  ⟨fun x => (g (col x)).val x, fun u => (g _).property u⟩

private theorem agree (g : Bool → Pinned G) (b : Bool) {x : Fin G.nV}
    (mem : x ∈ (side t col b).vertices) : (paste col g).val x = (g b).val x := by
  rcases (side_iff t col b _).1 mem with ht|hc
  · obtain ⟨s,rfl⟩ := terminal_of_notOrdinary ht
    rw [(paste col g).property,(g b).property]
  · simp [paste,hc]

private theorem partition (nd : NoSleeves.NoDirect c)
    (mono : ∀ e, 0 < c e → IsOrdinaryEdge G e → col (G.edge e).1 = col (G.edge e).2)
    (e : Fin G.nE) : (side t col false).mask c e + (side t col true).mask c e = c e := by
  rcases Nat.eq_zero_or_pos (c e) with z|p
  · simp [ComponentSlice.mask,z]
  · cases ch : chosen col e <;> simp [ComponentSlice.mask,assigned t col nd mono e p,ch]

private theorem price (nd : NoSleeves.NoDirect c)
    (mono : ∀ e, 0 < c e → IsOrdinaryEdge G e → col (G.edge e).1 = col (G.edge e).2)
    (g : Bool → Pinned G) :
    pinnedCost c (paste col g) = pinnedCost ((side t col false).mask c) (g false) +
      pinnedCost ((side t col true).mask c) (g true) := by
  unfold pinnedCost dualCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases Nat.eq_zero_or_pos (c e) with z|pos
  · simp [ComponentSlice.mask,z]
  have same (b : Bool) (h : chosen col e = b) :
      lengthOf (G:=G) (paste col g).val e = lengthOf (G:=G) (g b).val e := by
    have keep := (assigned t col nd mono e pos b).2 h
    simp only [lengthOf,agree t col g b keep.1,agree t col g b keep.2]
  cases ch : chosen col e <;> simp [ComponentSlice.mask,assigned t col nd mono e pos,ch,same _ ch]

/-- A closed proper two-part ordinary partition would solve the parent by
the two smaller optima and a pasted price. -/
theorem impossible (B : NormalizedObstruction n m k) (hk : 0 < k)
    (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H) (nd : NoSleeves.NoDirect B.c)
    (col : Fin B.G.nV → Bool)
    (mono : ∀ e, 0 < B.c e → IsOrdinaryEdge B.G e → col (B.G.edge e).1 = col (B.G.edge e).2)
    (both : ∀ b, ∃ v, Ordinary B.G v ∧ col v ≠ b) : False := by
  have solve (b : Bool) : GridOpt B.G ((side t col b).mask B.c) k := by
    let S := side t col b
    obtain ⟨v,ord,ncol⟩ := both b
    have less : S.network.nV < B.G.nV := S.fewer (u:=v) (by simpa [S,side_iff,ord] using ncol)
    apply S.grid_mask hk B.c (dual _)
    exact B.smaller _ _ (S.normal _ B.normal (closed t col b nd mono))
      ((lt_or_eq_of_le (S.mass_le B.c)).imp id (fun eq => ⟨eq,less⟩))
  choose F opt grid using solve
  have result (b : Bool) : ∃ g : Pinned B.G,
      value (F b) = pinnedCost ((side t col b).mask B.c) g := by
    let d := (side t col b).mask B.c
    obtain ⟨J,g,nn,cap,h⟩ := dual B.G (fun e => (d e : ℝ)) (fun _ => Nat.cast_nonneg _)
    change value J = pinnedCost d g at h
    exact ⟨g,le_antisymm (weakDuality (pinned_admissible g.val g.property) (opt b).1)
      (h.symm.le.trans ((opt b).2 J ⟨nn,cap⟩))⟩
  choose g priceEq using result
  have gain : value (F false ++ F true) = pinnedCost B.c (paste col g) := by
    rw [price t col nd mono,← priceEq false,← priceEq true]
    simp [value]
  apply B.bad
  refine ⟨F false ++ F true,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim ((opt false).1.1 z) ((opt true).1.1 z)
  · intro e
    have hc := partition t col nd mono e
    simpa [load,← Nat.cast_add,hc] using add_le_add ((opt false).1.2 e) ((opt true).1.2 e)
  · intro R h
    exact (weakDuality (pinned_admissible (paste col g).val (paste col g).property) h).trans_eq gain.symm
  · intro z hz
    exact (List.mem_append.mp hz).elim (grid false z) (grid true z)

end CorePartition

/-- Ordinary positive-capacity edges join any two ordinary vertices of the
minimum obstruction after removing direct terminal edges. -/
theorem NormalizedObstruction.connected (B : NormalizedObstruction n m k) (hk : 0 < k)
    (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H) (nd : NoSleeves.NoDirect B.c)
    {u v : Fin B.G.nV} (ou : Ordinary B.G u) (ov : Ordinary B.G v) :
    Reach B.G.edge (fun e => 0 < B.c e ∧ IsOrdinaryEdge B.G e) u v := by
  classical
  let P := fun e => 0 < B.c e ∧ IsOrdinaryEdge B.G e
  by_contra no
  let col (x : Fin B.G.nV) := decide (Reach B.G.edge P u x)
  apply CorePartition.impossible B hk t dual nd col
  · intro e pos ord
    have link := Reach.edge (edge:=B.G.edge) (allowed:=P) e ⟨pos,ord⟩
    apply decide_eq_decide.mpr
    exact ⟨fun h => h.trans link,fun h => h.trans link.symm⟩
  · intro b
    cases b
    · exact ⟨u,ou,by simp [col,Reach.refl]⟩
    · exact ⟨v,ov,by simpa [col,P] using no⟩

theorem NormalizedObstruction.ordinary_walk (B : NormalizedObstruction n m k) (hk : 0 < k)
    (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H) (nd : NoSleeves.NoDirect B.c)
    {u v : Fin B.G.nV} (ou : Ordinary B.G u) (ov : Ordinary B.G v) :
    ∃ xs, B.G.WalksTo u xs v ∧ (∀ x ∈ xs.map Prod.snd, Ordinary B.G x) ∧
      ∀ e ∈ xs.map Prod.fst, 0 < B.c e := by
  obtain ⟨xs,hw,edges⟩ := FourValent.to_walk (B.connected hk t dual nd ou ov)
  refine ⟨xs,hw,?_,fun e h => (edges e h).1⟩
  clear ou ov
  induction xs generalizing u with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨e,x⟩
    have he := (edges e List.mem_cons_self).2
    have hx : Ordinary B.G x := by
      rcases hw.1 with h|h
      · simpa only [h] using he.2
      · simpa only [h] using he.1
    intro z hz
    rcases List.mem_cons.mp hz with rfl|tail
    · exact hx
    · exact ih hw.2 (fun j hj => edges j (List.mem_cons_of_mem _ hj)) z tail

/-- The same minimum obstruction can simultaneously be chosen positive,
free of direct terminal edges, and connected on ordinary vertices. -/
theorem connected_positive_obstruction_of_failure (fail : ¬ EulerBound n m k) (hk : 0 < k)
    (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ B : NormalizedObstruction n m k, (∀ e, B.c e = 1) ∧ NoSleeves.NoDirect B.c ∧
      ∀ u v, Ordinary B.G u → Ordinary B.G v →
      ∃ xs, B.G.WalksTo u xs v ∧ (∀ x ∈ xs.map Prod.snd, Ordinary B.G x) ∧
        ∀ e ∈ xs.map Prod.fst, 0 < B.c e := by
  obtain ⟨A⟩ := normalized_obstruction_of_failure fail
  let R := A.withoutDirect (dual A.G)
  have nd : NoSleeves.NoDirect R.c := NoSleeves.residual_noDirect A.G A.c
  have nd' : NoSleeves.NoDirect R.pruned.c := by
    intro e s t h
    exact nd (PrunedEdges.original R.G R.c e) s t h
  exact ⟨R.pruned,R.pruned_one,nd',fun _ _ => R.pruned.ordinary_walk hk t dual nd'⟩

end
end Multiflow.DoubleClique.Island

