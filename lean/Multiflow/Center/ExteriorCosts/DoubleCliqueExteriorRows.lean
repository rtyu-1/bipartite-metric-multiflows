import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorLower
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUncrossing
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologySubcubic

/-! Three freely specifiable labels at a physical star with a single true arm.
All three child witnesses use one integer function on these rows. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open CutParity CenterSplit
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
variable {D : FourFork B.G B.c v} {s : Terminal n m}

abbrev Row (n m : ℕ) := Fin 3 → Site n m

def fill (s : Terminal n m) (U : Row n m) : FourPorts → Site n m
  | (0,false) => natural s
  | (0,true) => U 0
  | (1,false) => U 1
  | (1,true) => U 2

def readRow (U : FourPorts → Site n m) : Row n m := ![U (0,true), U (1,false), U (1,true)]

theorem read_fill (s : Terminal n m) (U : Row n m) : readRow (fill s U) = U := by
  funext k; fin_cases k <;> rfl

def pairing : Fin 3 → Equiv.Perm FourPorts := ![Equiv.refl _,uncross,outsidePair]

/-- Port (0,false) is the actual terminal arm. All other neighbors are ordinary. -/
structure SingleArm (D : FourFork B.G B.c v) (s : Terminal n m) : Prop where
  root : D.neighbor (0,false) = B.G.terminal s
  ordinary : ∀ i, i ≠ (0,false) → Ordinary B.G (D.neighbor i)
  injective : Function.Injective D.neighbor

namespace SingleArm
variable (S : SingleArm D s)

/-- The neighbor-injectivity in the row interface follows from physical minimality. -/
theorem of_physical (dual : ∀ H : Network n m, PinnedDuality H)
    (root : D.neighbor (0,false) = B.G.terminal s)
    (ordinary : ∀ i, i ≠ (0,false) → Ordinary B.G (D.neighbor i)) : SingleArm D s := by
  obtain ⟨_,_,noPar,_⟩ := B.subcubic_at dual s v D.ordinary
  refine ⟨root,ordinary,?_⟩
  intro i j eq
  by_contra ne
  exact noPar ⟨D.arm i,D.arm j,D.neighbor j,D.arm.injective.ne ne,
    by rw [B.one]; decide,by rw [B.one]; decide,eq ▸ D.joined i,D.joined j⟩

def profileOf (U : Row n m) : Profile D :=
  ⟨fill s U,profile_of_labels D S.injective _ (by
    intro i t hit
    by_cases h : i = (0,false)
    · subst i
      rw [S.root] at hit
      rw [← B.G.terminal_injective hit]
      rfl
    · exact (S.ordinary i h t hit).elim)⟩

theorem recover (U : Profile D) : S.profileOf (readRow U.val) = U := by
  apply Subtype.ext
  funext i
  obtain ⟨f,h⟩ := U.property
  have own := congrFun h (0,false)
  change f.val (D.neighbor (0,false)) = U.val (0,false) at own
  rw [S.root,f.property] at own
  rcases i with ⟨k,b⟩
  fin_cases k <;> cases b <;> first | exact own | rfl

private theorem euler : InnerEuler B.G B.c := fun x h => by rw [B.normal.2 x h]; decide

noncomputable def price (U : Row n m) : ℤ :=
  2 * (parity D (S.profileOf U) euler).choose + (midpointCount (fill s U) : ℤ)

theorem cast_price (U : Row n m) : (S.price U : ℝ) = cost D (S.profileOf U) := by
  have h := (parity D (S.profileOf U) euler).choose_spec
  simpa [price,profileOf] using h.symm

def rowParity (U : Row n m) : ℤ := midIndicator (U 0) + (midIndicator (U 1) : ℤ) + midIndicator (U 2)

theorem price_parity (U : Row n m) : S.price U % 2 = rowParity U % 2 := by
  have h : midpointCount (fill s U) = midIndicator (U 0) + midIndicator (U 1) + midIndicator (U 2) := by
    cases s <;> simp [midpointCount,fill,natural,midIndicator,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega
  unfold price rowParity
  rw [h]
  push_cast
  omega

private theorem read_sharp (P : Profile D) (σ : Equiv.Perm FourPorts)
    (eq : cost D P + (chords σ P.val : ℝ) = -2) :
    S.price (readRow P.val) = -2 - (chords σ (fill s (readRow P.val)) : ℤ) := by
  have rec := S.recover P
  have hprice := (S.cast_price (readRow P.val)).trans (congrArg (cost D) rec)
  have hlabels : fill s (readRow P.val) = P.val := congrArg Subtype.val rec
  rw [hlabels]
  exact_mod_cast (show (S.price (readRow P.val) : ℝ) = -2 - (chords σ P.val : ℝ) by linarith)

/-- Every seed is the extension of a minimizing pin of that actual split child. -/
theorem sharp_rows (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (W : Fin 3 → Row n m) (g : ∀ i : Fin 3, Pinned (D.permuted (pairing i)).network),
      ∀ i, g i ∈ minimizers _ (D.permuted (pairing i)).capacity ∧
        S.profileOf (W i) = profile D (extension D (pairing i) (g i)) ∧
        S.price (W i) = -2 - (chords (pairing i) (fill s (W i)) : ℤ) := by
  classical
  have sh i := (sharp_split D dual (pairing i)).2
  choose g opt eq using sh
  let P (i : Fin 3) := profile D (extension D (pairing i) (g i))
  exact ⟨fun i => readRow (P i).val,g,fun i => ⟨opt i,S.recover (P i),S.read_sharp (P i) (pairing i) (eq i)⟩⟩

def pairRows (op : Site n m → Site n m → Site n m) (U V : Row n m) : Row n m := fun j => op (U j) (V j)

private theorem paired (op : Site n m → Site n m → Site n m) (id : ∀ z, op z z = z) (U V : Row n m) :
    S.profileOf (pairRows op U V) = combineProfile D op id (S.profileOf U) (S.profileOf V) := by
  apply Subtype.ext; funext i
  rw [combination_at]; rcases i with ⟨k,b⟩; fin_cases k <;> cases b <;> first | exact (id _).symm | rfl

theorem uncross (U V : Row n m) :
    2 * S.price (pairRows SitePrice.meet U V) + S.price (pairRows SitePrice.join U V) +
      S.price (pairRows SitePrice.join V U) ≤ 2 * (S.price U + S.price V) := by
  have h := submodular D (S.profileOf U) (S.profileOf V)
  rw [← S.paired,← S.paired,← S.paired] at h
  simp only [← S.cast_price] at h
  exact_mod_cast h

end SingleArm
end Multiflow.DoubleClique.Island.ExteriorPrice
