import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueLaneCount
import Mathlib.Algebra.BigOperators.Fin

/-! Pair full directed lane copies by their local ordinal, without expanding
their bundle multiplicities into an array of copies. -/
namespace Multiflow.DoubleClique.FullLanePairing

variable {M : ℕ} {S : Type*} [DecidableEq S]

abbrev Token (width : Fin M → ℕ) := (i : Fin M) × Fin (width i)
def total (width : Fin M → ℕ) (site : Fin M → S) (x : S) :=
  ∑ i, if site i=x then width i else 0

private def widths (width : Fin M → ℕ) (site : Fin M → S) (x : S) (i : Fin M) :=
  if site i=x then width i else 0

/-- Give a token its position among the incoming or outgoing copies at x.
The dependent sum equivalence uses cumulative bundle widths. -/
def rank (width : Fin M → ℕ) (site : Fin M → S) (t : Token width) :
    Fin (total width site (site t.1)) :=
  @finSigmaFinEquiv M (widths width site (site t.1))
    ⟨t.1,⟨t.2.val,by simp [widths]⟩⟩

private theorem memberSite (width : Fin M → ℕ) (site : Fin M → S) (x : S)
    (u : Token (widths width site x)) : site u.1=x := by
  by_contra no
  have h := u.2.isLt
  simp [widths,no] at h

/-- Recover a full copy from its site-local position. -/
def atRank (width : Fin M → ℕ) (site : Fin M → S) (x : S) (i : Fin (total width site x)) :
    Token width :=
  let u := (@finSigmaFinEquiv M (widths width site x)).symm i
  ⟨u.1,⟨u.2.val,by simpa [widths,memberSite width site x u] using u.2.isLt⟩⟩

theorem atRank_site (width : Fin M → ℕ) (site : Fin M → S) (x : S) (i : Fin (total width site x)) :
    site (atRank width site x i).1 = x :=
  memberSite width site x _

theorem atRank_rank (width : Fin M → ℕ) (site : Fin M → S) (t : Token width) :
    atRank width site (site t.1) (rank width site t) = t := by
  let f := @finSigmaFinEquiv M (widths width site (site t.1))
  let u : Token (widths width site (site t.1)) := ⟨t.1,⟨t.2.val,by simp [widths]⟩⟩
  have back := f.symm_apply_apply u
  have h₁ := congrArg Sigma.fst back
  have h₂ := congrArg (fun z : Token (widths width site (site t.1)) => z.2.val) back
  exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg width h₁)).2 h₂)

theorem rank_atRank (width : Fin M → ℕ) (site : Fin M → S) (x : S) (i : Fin (total width site x)) :
    (rank width site (atRank width site x i)).val = i.val := by
  let u := (@finSigmaFinEquiv M (widths width site x)).symm i
  have same := memberSite width site x u
  change ((@finSigmaFinEquiv M (widths width site (site u.1))) ⟨u.1,⟨u.2.val,_⟩⟩).val = i.val
  rw [finSigmaFinEquiv_apply]
  have inv := congrArg Fin.val ((@finSigmaFinEquiv M (widths width site x)).apply_symm_apply i)
  change (finSigmaFinEquiv u).val = i.val at inv
  rw [finSigmaFinEquiv_apply] at inv
  simpa only [same] using inv

/-- At an ordinary site, match equal ordinal positions in the arrival and
departure lists. No turn is made through a terminal site. -/
def next (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (t : Token width) :
    Option (Token width) :=
  let x := arr t.1
  let i := (rank width arr t).val
  if h : pin x = false ∧ i < total width dep x then some (atRank width dep x ⟨i,h.2⟩) else none

theorem next_iff (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (t s : Token width) :
    next width arr dep pin t = some s ↔ arr t.1=dep s.1 ∧ pin (arr t.1)=false ∧
      (rank width arr t).val = (rank width dep s).val := by
  constructor
  · intro h
    unfold next at h
    dsimp only at h
    split at h
    next tr =>
      cases h
      exact ⟨(atRank_site ..).symm,tr.1,(rank_atRank width dep (arr t.1) ⟨(rank width arr t).val,tr.2⟩).symm⟩
    next => contradiction
  · rintro ⟨site,ordinary,eq⟩
    have atSlot := (rank width dep s).isLt
    have ok : (rank width arr t).val < total width dep (arr t.1) :=
      (eq.trans_lt atSlot).trans_eq (congrArg (total width dep) site.symm)
    simp only [next,dif_pos (And.intro ordinary ok),Option.some.injEq]
    rw [← atRank_rank width dep s]
    congr 1
    exact (Fin.heq_ext_iff (congrArg (total width dep) site)).2 eq

/-- Every genuine successor has this unique predecessor. -/
theorem inverse (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (t s : Token width) :
    next width arr dep pin t = some s ↔ next width dep arr pin s = some t := by
  rw [next_iff,next_iff]
  constructor <;> rintro ⟨eq,p,ranked⟩ <;> exact ⟨eq.symm,eq ▸ p,ranked.symm⟩

theorem injective_next (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool)
    {t u s : Token width} (a : next width arr dep pin t = some s) (b : next width arr dep pin u = some s) :
    t = u := Option.some.inj (((inverse ..).mp a).symm.trans ((inverse ..).mp b))

def starts (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (x : S) : ℕ :=
  total width dep x - (if pin x then 0 else total width arr x)

/-- Index exactly the unmatched outgoing suffix, including every outgoing
copy at a terminal. Its length is the excess of outgoing over incoming full
lanes, without allocating either list. -/
def startAt (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (x : S)
    (j : Fin (starts width arr dep pin x)) : Token width :=
  let bound := if pin x then 0 else total width arr x
  atRank width dep x ⟨bound+j.val,by have h := j.isLt; change _ < total width dep x - bound at h; omega⟩

theorem startAt_no_predecessor (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (x : S)
    (j : Fin (starts width arr dep pin x)) :
    next width dep arr pin (startAt width arr dep pin x j) = none := by
  let b := if pin x then 0 else total width arr x
  let idx : Fin (total width dep x) := ⟨b+j.val,by
    have h := j.isLt
    change j.val < total width dep x - b at h
    omega⟩
  change next width dep arr pin (atRank width dep x idx) = none
  have home := atRank_site width dep x idx
  have slot := rank_atRank width dep x idx
  unfold next
  dsimp only
  apply dif_neg
  intro h
  have pt : pin x = false := (congrArg pin home).symm.trans h.1
  have small := h.2.trans_eq (congrArg (total width arr) home)
  rw [slot] at small
  change (if pin x then 0 else total width arr x) + j.val < total width arr x at small
  simp [pt] at small

/-- Conversely every copy without a predecessor has exactly its own suffix
position at its departure site. -/
theorem startAt_surjective (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (s : Token width)
    (none : next width dep arr pin s = none) :
    ∃ j : Fin (starts width arr dep pin (dep s.1)), startAt width arr dep pin (dep s.1) j = s := by
  let x := dep s.1
  let i := (rank width dep s).val
  let b := if pin x then 0 else total width arr x
  have lo : b ≤ i := by
    cases p : pin x with
    | true => simp [b,p]
    | false =>
      by_contra h
      have lt : i < total width arr x := by simpa [b,p] using Nat.lt_of_not_ge h
      have yes : pin (dep s.1) = false ∧ (rank width dep s).val < total width arr (dep s.1) := ⟨p,lt⟩
      simp [next,yes] at none
  let j : Fin (starts width arr dep pin x) := ⟨i-b,by
    have hi := (rank width dep s).isLt
    change i < total width dep x at hi
    change i-b < total width dep x-b
    omega⟩
  refine ⟨j,?_⟩
  apply Eq.trans _ (atRank_rank width dep s)
  apply congrArg (atRank width dep x)
  apply Fin.ext
  change b+(i-b) = i
  omega

theorem startAt_injective (width : Fin M → ℕ) (arr dep : Fin M → S) (pin : S → Bool) (x : S) :
    Function.Injective (startAt width arr dep pin x) := by
  intro i j eq
  apply Fin.ext
  have rank_eq := congrArg (fun t => (rank width dep t).val) eq
  unfold startAt at rank_eq
  dsimp only at rank_eq
  simp only [rank_atRank] at rank_eq
  omega

end Multiflow.DoubleClique.FullLanePairing
