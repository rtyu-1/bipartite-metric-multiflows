import Multiflow.Model.Duality.DoubleCliqueFreeDuality

/-! Active local price rows on a connected island with physical terminal
stubs. A common real witness strictly slack on the interior edges forces
each active row to equal a constant-site row on *every* capacity vector. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

private theorem zero_price_of_slack (l : Fin G.nE → ℝ) (adm : Admissible G l) (F : Stock G)
    (nn : ∀ z ∈ F, 0 ≤ z.2) (C : Fin G.nE → ℝ) (cap : ∀ e, load F e ≤ C e)
    (tight : value F = ∑ e, l e * C e) {e : Fin G.nE} (slack : load F e < C e) : l e = 0 := by
  have terms (j : Fin G.nE) := mul_le_mul_of_nonneg_left (cap j) (adm.1 j)
  have eq := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => terms j)).antisymm
    (tight ▸ realWeakDuality l adm F nn (load F) (fun _ => le_rfl))
  have each := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => terms j)).mp eq
  rcases (adm.1 e).eq_or_lt with h|pos
  · exact h.symm
  · exact False.elim ((mul_lt_mul_of_pos_left slack pos).ne (each e (Finset.mem_univ e)))

/-- Each nonloop edge is internal or is one physical terminal stub. Loops at
discarded vertices cost zero at every potential. A label may have many
stubs, possibly attached at different ordinary gates. -/
structure LocalIsland (G : Network n m) where
  core : Set (Fin G.nV)
  base : Fin G.nV
  ordinary : ∀ v ∈ core, ∀ t, v ≠ G.terminal t
  stub : Fin G.nE → Option (Terminal n m)
  internal : ∀ e, stub e = none → (G.edge e).1 = (G.edge e).2 ∨
    ((G.edge e).1 ∈ core ∧ (G.edge e).2 ∈ core)
  attached : ∀ e t, stub e = some t → ∃ v ∈ core, G.Joins e (G.terminal t) v
  connected : ∀ v ∈ core, ∃ xs, G.WalksTo base xs v ∧
    ∀ e ∈ xs.map Prod.fst, stub e = none

namespace LocalIsland

noncomputable def constantRow (I : LocalIsland G) (q : Site n m) (C : Fin G.nE → ℝ) : ℝ :=
  ∑ e, (match I.stub e with
    | none => 0
    | some t => (siteDist (natural t) q : ℝ) / 2) * C e

private theorem labels_on_walk (f : Pinned G) (I : LocalIsland G)
    (edge : ∀ e, I.stub e = none → f.val (G.edge e).1 = f.val (G.edge e).2)
    (xs : List (Fin G.nE × Fin G.nV)) {u v} (h : G.WalksTo u xs v)
    (inside : ∀ e ∈ xs.map Prod.fst, I.stub e = none) : f.val u = f.val v := by
  induction xs generalizing u with
  | nil => exact congrArg f.val h
  | cons z xs ih =>
    have head := edge z.1 (inside z.1 (by simp))
    have tail := ih h.2 (fun j hj => inside j (List.mem_cons_of_mem _ hj))
    refine Eq.trans ?_ tail
    rcases h.1 with hv|hv
    · simpa only [hv] using head
    · simpa only [hv] using head.symm

private theorem eq_constant_row (I : LocalIsland G) (f : Pinned G) (q : Site n m)
    (const : ∀ v ∈ I.core, f.val v = q) (C : Fin G.nE → ℝ) :
    ∑ e, lengthOf (G := G) f.val e * C e = I.constantRow q C := by
  unfold constantRow
  apply Finset.sum_congr rfl
  intro e _
  cases h : I.stub e with
  | none =>
    rcases I.internal e h with loop | ⟨hu,hv⟩
    · simp [lengthOf,loop,(siteDist_eq_zero _ _).mpr rfl]
    · simp [lengthOf,const _ hu,const _ hv,(siteDist_eq_zero q q).mpr rfl]
  | some t =>
    obtain ⟨v,hv,ht|ht⟩ := I.attached e t h
    · simp [lengthOf,ht,const v hv,f.property]
    · simp [lengthOf,ht,const v hv,f.property,siteDist_symm q (natural t)]

/-- Equality in the physical capacity-price inequality forces an active
potential to be constant on the core, and its whole capacity row agrees
with that constant-site row, even away from the witness. -/
theorem active_eq_constant (I : LocalIsland G) (C : Fin G.nE → ℝ) (F : Stock G)
    (nn : ∀ z ∈ F, 0 ≤ z.2) (cap : ∀ e, load F e ≤ C e)
    (slack : ∀ e, I.stub e = none → (G.edge e).1 ≠ (G.edge e).2 → load F e < C e) (f : Pinned G)
    (tight : value F = ∑ e, lengthOf (G := G) f.val e * C e) :
    (∀ v ∈ I.core, f.val v = f.val I.base) ∧
    ∀ D : Fin G.nE → ℝ, ∑ e, lengthOf (G := G) f.val e * D e = I.constantRow (f.val I.base) D := by
  have edge (e) (he : I.stub e = none) : f.val (G.edge e).1 = f.val (G.edge e).2 := by
    by_cases loop : (G.edge e).1 = (G.edge e).2
    · exact congrArg f.val loop
    have zero := zero_price_of_slack _ (pinned_admissible f.val f.property) F nn C cap tight
      (slack e he loop)
    apply (siteDist_eq_zero _ _).mp
    change (siteDist _ _ : ℝ) / 2 = 0 at zero
    exact_mod_cast (show (siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) : ℝ) = 0 by linarith)
  have const (v) (hv : v ∈ I.core) : f.val v = f.val I.base := by
    obtain ⟨xs,h,inside⟩ := I.connected v hv
    exact (labels_on_walk f I edge xs h inside).symm
  exact ⟨const,eq_constant_row I f _ const⟩

private noncomputable def extend (q : Site n m) : Pinned G := by
  classical
  let f (v : Fin G.nV) := if h : ∃ t, G.terminal t = v then natural h.choose else q
  refine ⟨f,fun t => ?_⟩
  simp only [f, dif_pos (show ∃ a, G.terminal a = G.terminal t from ⟨t,rfl⟩)]
  apply congrArg natural
  exact G.terminal_injective (show ∃ a, G.terminal a = G.terminal t from ⟨t,rfl⟩).choose_spec

/-- Every constant-site row has a pinned physical realization, regardless
of the number or placement of stubs attached to the same terminal. -/
theorem constant_row_realized (I : LocalIsland G) (q : Site n m) :
    ∃ f : Pinned G, ∀ D : Fin G.nE → ℝ,
      ∑ e, lengthOf (G := G) f.val e * D e = I.constantRow q D := by
  classical
  refine ⟨extend q,eq_constant_row I _ q ?_⟩
  intro v hv
  have no : ¬∃ t, G.terminal t = v := fun ⟨t,h⟩ => I.ordinary v hv t h.symm
  exact dif_neg no

/-- The finite set of active physical row functions coincides with the
active constant-site row functions. Equality is on all capacity vectors,
so it also preserves the linear parts under any affine stub perturbation. -/
theorem active_rows_iff (I : LocalIsland G) (C : Fin G.nE → ℝ) (F : Stock G)
    (nn : ∀ z ∈ F, 0 ≤ z.2) (cap : ∀ e, load F e ≤ C e)
    (slack : ∀ e, I.stub e = none → (G.edge e).1 ≠ (G.edge e).2 → load F e < C e)
    (row : (Fin G.nE → ℝ) → ℝ) :
    (∃ f : Pinned G, value F = row C ∧
      ∀ D, (∑ e, lengthOf (G := G) f.val e * D e) = row D) ↔
    (∃ q : Site n m, value F = row C ∧ ∀ D, I.constantRow q D = row D) := by
  constructor
  · rintro ⟨f,tight,eq⟩
    have h := (I.active_eq_constant C F nn cap slack f (tight.trans (eq C).symm)).2
    exact ⟨_,tight,fun D => (h D).symm.trans (eq D)⟩
  · rintro ⟨q,tight,eq⟩
    obtain ⟨f,h⟩ := I.constant_row_realized q
    exact ⟨f,tight,fun D => (h D).trans (eq D)⟩

/-- Total capacity of the physical stubs carrying one pooled label. -/
noncomputable def rootMass (I : LocalIsland G) (C : Fin G.nE → ℝ) (t : Terminal n m) : ℝ :=
  ∑ e, if I.stub e = some t then C e else 0

theorem constantRow_by_root (I : LocalIsland G) (C : Fin G.nE → ℝ) (q : Site n m) :
    I.constantRow q C =
      ∑ t : Terminal n m, ((siteDist (natural t) q : ℝ) / 2) * I.rootMass C t := by
  classical
  simp_rw [rootMass,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  cases h : I.stub e with
  | none => simp [h,mul_ite]
  | some t => simp [h,mul_ite]

/-- The physical constant rows are the neutral/midpoint cost rows in
the doubled Γ metric, with the individual stub capacities summed by label. -/
theorem doubled_row_eq_cost (I : LocalIsland G) (C : Fin G.nE → ℝ) (q : Site n m) :
    2 * I.constantRow q C =
      cost (fun i => I.rootMass C (.inl i)) (fun j => I.rootMass C (.inr j)) q := by
  classical
  rw [I.constantRow_by_root, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
  unfold cost
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have eq : siteDist (natural (Sum.inl i)) q = leftPrice i q := by cases q <;> rfl
    rw [eq]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    have eq : siteDist (natural (Sum.inr j)) q = rightPrice j q := by cases q <;> rfl
    rw [eq]
    ring

end LocalIsland
end Multiflow.DoubleClique.Island
