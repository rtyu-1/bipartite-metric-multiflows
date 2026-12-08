import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier

/-! A same-side natural nomination can turn a midpoint nomination on
another port into a natural one. The substituted row has a minimizing
pin on the actual split child. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SitePrice
open private barrier_chord natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
open private restrictPin recover from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice
variable {n m : ℕ}

private theorem recover_restriction {G : Network n m} {c : Fin G.nE → ℕ}
    {v : Fin G.nV} (D : FourFork G c v) (σ : Equiv.Perm FourPorts) (f : Pinned G) :
    CenterSplit.extension D σ (restrictPin (D.permuted σ) f) = D.atSite f .center :=
  recover D σ f

open SingleArm

private theorem promotion_sites {s c : Terminal n m} {a : Fin n} {d : Fin m}
    (same : dist s c=2) (fs : siteDist (.midpoint a d) (natural s)=3)
    (fc : siteDist (.midpoint a d) (natural c)=3) :
    ∃ b : Terminal n m, dist s b=1 ∧
      meet (natural s) (natural c)=.center ∧ meet (natural c) (natural s)=.center ∧
      meet (natural s) (.midpoint a d)=.center ∧ meet (natural c) (.midpoint a d)=.center ∧
      join (.midpoint a d) (natural s)=natural b ∧ join (.midpoint a d) (natural c)=natural b := by
  cases s with
  | inl s =>
    cases c with
    | inr c => simp [dist] at same
    | inl c =>
      refine ⟨.inr d,rfl,?_⟩
      simp [natural,meet,join,dist,siteDist,leftPrice] at *
      exact ⟨same, Ne.symm same, fs, fc, Ne.symm fs, Ne.symm fc⟩
  | inr s =>
    cases c with
    | inl c => simp [dist] at same
    | inr c =>
      refine ⟨.inl a,rfl,?_⟩
      simp [natural,meet,join,dist,siteDist,rightPrice] at *
      exact ⟨same, Ne.symm same, fs, fc, Ne.symm fs, Ne.symm fc⟩

theorem Table.replace_midpoint {s c : Terminal n m} {W F} (T : Table s W F)
    (i j : Fin 3) (ij : i≠j) (a : Fin n) (d : Fin m)
    (same : dist s c=2) (fs : siteDist (.midpoint a d) (natural s)=3)
    (fc : siteDist (.midpoint a d) (natural c)=3)
    (hm : F (barrier s (.midpoint a d) i) = -2)
    (hc : F (barrierRow s c j) = -2) :
    ∃ b : Terminal n m, dist s b=1 ∧ F (barrierRow s b i) = -2 := by
  obtain ⟨b,cross,sc,cs,sm,cm,ms,mc⟩ := promotion_sites same fs fc
  let X := barrierRow s c j
  let Y := barrier s (.midpoint a d) i
  have M : pairRows meet X Y = fun _ => .center := by
    funext k
    by_cases h : j=k
    · have g : i≠k := fun e => ij (e.trans h.symm)
      simp [pairRows,X,Y,barrierRow,barrier,h,g,sm]
    · by_cases g : i=k <;> simp [pairRows,X,Y,barrierRow,barrier,h,g,cs,cm]
  have L : pairRows join X Y = X := by
    funext k
    by_cases h : j=k <;> simp [X,pairRows,barrierRow,barrier,h,natural_join]
  have R : pairRows join Y X = barrierRow s b i := by
    funext k
    by_cases h : j=k <;> by_cases g : i=k <;>
      simp [pairRows,X,Y,barrierRow,barrier,h,g,natural_join,ms,mc]
  have bound := T.uncross X Y
  rw [M,L,R,T.center] at bound
  change F X = -2 at hc
  change F Y = -2 at hm
  rw [hc,hm] at bound
  have lower := T.split (barrierRow s b i) i
  rw [barrier_chord] at lower
  unfold roundUp at lower
  exact ⟨b,cross,by omega⟩

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

/-- Every row attaining the split bound is realized by a minimizing
child pin, including rows obtained from other witnesses by uncrossing. -/
theorem SingleArm.realize_sharp (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (i : Fin 3) (U : Row n m) (tight : S.price U = -2 - (chords (pairing i) (fill s U) : ℤ)) :
    ∃ g : Pinned (D.permuted (pairing i)).network,
      g ∈ minimizers _ (D.permuted (pairing i)).capacity ∧
      S.profileOf U = profile D (CenterSplit.extension D (pairing i) g) := by
  let P := S.profileOf U
  let f := minimizingPin D P
  let R := D.permuted (pairing i)
  let g := restrictPin R f
  have lab := minimizing_labels D P
  have price := split_price D (pairing i) f
  change 2 * D.exteriorScore f + (chords (pairing i) (labels D f) : ℝ) = 2 * pinnedCost R.capacity g at price
  change labels D f = fill s U at lab
  rw [lab] at price
  have ht : (S.price U : ℝ) = -2 - (chords (pairing i) (fill s U) : ℝ) := by exact_mod_cast tight
  have ext := S.cast_price U
  change (S.price U : ℝ) = 2 * D.exteriorScore f - 2 * terminalCeiling B.G B.c at ext
  obtain ⟨g₀,H,_,opt,eq,loss⟩ := B.every_split_unit_loss R dual
  have same : pinnedCost R.capacity g = pinnedCost R.capacity g₀ := by linarith
  refine ⟨g,(mem_minimizers _ _).mpr (fun h => same ▸ (mem_minimizers _ _).mp opt h),?_⟩
  change P = profile D (CenterSplit.extension D (pairing i) (restrictPin R f))
  rw [recover_restriction D (pairing i) f]
  apply Subtype.ext
  funext j
  have val := congrFun lab j
  change fill s U j = (D.atSite f .center).val (D.neighbor j)
  simpa [FourFork.atSite,D.away] using val.symm

end Multiflow.DoubleClique.Island.ExteriorPrice
