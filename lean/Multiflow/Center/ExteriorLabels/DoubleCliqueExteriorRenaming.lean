import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorClosure

/-! Injective changes of root names preserve the numerical exterior bounds.
A single pair of injections covers the root, all three witness rows and one
specified trial center. -/
namespace Multiflow.DoubleClique.Island.SitePrice
variable {n m : ℕ}

def relabel {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) : Site n m → Site a b
  | .center => .center | .left i => .left (f i) | .right j => .right (g j)
  | .midpoint i j => .midpoint (f i) (g j)
@[simp] theorem dist_relabel {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) (p q : Site n m) :
    siteDist (relabel f g p) (relabel f g q) = siteDist p q := by
  cases p <;> cases q <;> simp [relabel,siteDist,leftPrice,rightPrice]
@[simp] theorem meet_relabel {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) (p q : Site n m) :
    meet (relabel f g p) (relabel f g q) = relabel f g (meet p q) := by
  cases p <;> cases q <;> simp only [relabel,meet,EmbeddingLike.apply_eq_iff_eq] <;> split_ifs <;> rfl
@[simp] theorem join_relabel {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) (p q : Site n m) :
    join (relabel f g p) (relabel f g q) = relabel f g (join p q) := by
  cases p <;> cases q <;> simp only [relabel,join,EmbeddingLike.apply_eq_iff_eq] <;> split_ifs <;> rfl

def renameTerminal {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) : Terminal n m → Terminal a b
  | .inl i => .inl (f i) | .inr j => .inr (g j)

@[simp] theorem natural_relabel {a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b) (s : Terminal n m) :
    natural (renameTerminal f g s) = relabel f g (natural s) := by cases s <;> rfl

end Multiflow.DoubleClique.Island.SitePrice

namespace Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
open SitePrice
variable {n m a b : ℕ} (f : Fin n ↪ Fin a) (g : Fin m ↪ Fin b)

def renameRow (U : Row n m) : Row a b := fun i => relabel f g (U i)

theorem fill_relabel (s : Terminal n m) (U : Row n m) (i : FourPorts) :
    fill (renameTerminal f g s) (renameRow f g U) i = relabel f g (fill s U i) := by
  rcases i with ⟨k,t⟩; fin_cases k <;> cases t <;> cases s <;> rfl

theorem rowParity_relabel (U : Row n m) : rowParity (renameRow f g U) = rowParity U := by
  have aux (z : Site n m) : midIndicator (relabel f g z) = midIndicator z := by cases z <;> rfl
  simp [rowParity,renameRow,aux]

theorem chords_relabel (s : Terminal n m) (U : Row n m) (σ : Equiv.Perm FourPorts) :
    chords σ (fill (renameTerminal f g s) (renameRow f g U)) = chords σ (fill s U) := by
  simp [chords,fill_relabel]

theorem localLower_relabel (s : Terminal n m) (U : Row n m) (z : Site n m) :
    localLower (renameTerminal f g s) (renameRow f g U) (relabel f g z) = localLower s U z := by
  have aux (x : Site n m) : central (relabel f g x) = central x := by cases x <;> rfl
  simp [localLower,centralExtension,portSum,star,fill_relabel,renameRow,aux]

theorem meet_rows_relabel (U V : Row n m) :
    pairRows meet (renameRow f g U) (renameRow f g V) = renameRow f g (pairRows meet U V) := by
  funext j; apply meet_relabel

theorem join_rows_relabel (U V : Row n m) :
    pairRows join (renameRow f g U) (renameRow f g V) = renameRow f g (pairRows join U V) := by
  funext j; apply join_relabel

private def leftCoord : Site n m → Option (Fin n)
  | .left a | .midpoint a _ => some a | _ => none
private def rightCoord : Site n m → Option (Fin m)
  | .right b | .midpoint _ b => some b | _ => none
private noncomputable def emb (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  S.equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
private theorem emb_hit (S : Finset (Fin n)) {i : Fin n} (h : i ∈ S) : ∃ j, emb S j = i :=
  ⟨S.equivFin ⟨i,h⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply _)⟩

/-- All labels needed for three seeds and one trial center are simultaneously
realized on at most eleven coordinates per color. Injections preserve both
equalities and disequalities. Either part may use no coordinates. -/
theorem three_rows_support (s : Terminal n m) (W : Fin 3 → Row n m) (z : Site n m) :
    ∃ k l : ℕ, k ≤ 11 ∧ l ≤ 11 ∧ ∃ (f : Fin k ↪ Fin n) (g : Fin l ↪ Fin m)
      (s' : Terminal k l) (W' : Fin 3 → Row k l) (z' : Site k l),
      renameTerminal f g s' = s ∧ (∀ i, renameRow f g (W' i) = W i) ∧ relabel f g z' = z := by
  let xs := [natural s,z,W 0 0,W 0 1,W 0 2,W 1 0,W 1 1,W 1 2,W 2 0,W 2 1,W 2 2]
  let L := (xs.filterMap leftCoord).toFinset
  let R := (xs.filterMap rightCoord).toFinset
  have pick (z : Site n m) (mem : z ∈ xs) : ∃ u, relabel (emb L) (emb R) u = z := by
    have left {i} (hit : leftCoord z = some i) := emb_hit L (i:=i) (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z,mem,hit⟩))
    have right {j} (hit : rightCoord z = some j) := emb_hit R (i:=j) (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z,mem,hit⟩))
    cases z with
    | center => exact ⟨.center,rfl⟩
    | left _ => obtain ⟨a,h⟩ := left rfl; exact ⟨.left a,congrArg Site.left h⟩
    | right _ => obtain ⟨b,h⟩ := right rfl; exact ⟨.right b,congrArg Site.right h⟩
    | midpoint _ _ => obtain ⟨a,h⟩ := left rfl; obtain ⟨b,k⟩ := right rfl; exact ⟨.midpoint a b,by simp [relabel,h,k]⟩
  have small {α : Type} [DecidableEq α] (f : Site n m → Option α) : (xs.filterMap f).toFinset.card ≤ 11 :=
    (List.toFinset_card_le _).trans (List.length_filterMap_le f xs)
  have original : ∃ x, renameTerminal (emb L) (emb R) x = s := by
    cases s with
    | inl i =>
      have mem : i ∈ L := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.left i,by simp [xs,natural],rfl⟩)
      obtain ⟨u,h⟩ := emb_hit L mem
      exact ⟨.inl u,congrArg Sum.inl h⟩
    | inr j =>
      have mem : j ∈ R := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.right j,by simp [xs,natural],rfl⟩)
      obtain ⟨u,h⟩ := emb_hit R mem
      exact ⟨.inr u,congrArg Sum.inr h⟩
  have nodes (i j : Fin 3) := pick (W i j) (by fin_cases i <;> fin_cases j <;> simp [xs])
  choose W' nod using nodes
  obtain ⟨root,hr⟩ := original
  obtain ⟨w,hw⟩ := pick z (by simp [xs])
  exact ⟨L.card,R.card,small _,small _,emb L,emb R,root,W',w,hr,fun i => funext (nod i),hw⟩

end Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
