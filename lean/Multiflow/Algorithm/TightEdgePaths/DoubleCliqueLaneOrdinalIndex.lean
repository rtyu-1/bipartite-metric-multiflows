import Multiflow.Optimization.SupportReduction.DoubleCliqueFullLanePairing
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse

/-! Indexed local ranks for lane bundles. An inverse-rank scan reads the
cached site, width and prefix of each bundle at most once. Its time does
not depend on the ordinal or the common path denominator. -/
namespace Multiflow.DoubleClique.FullLanePairing
open AlgorithmArithmeticSparse
variable {M : ℕ} {S : Type} [DecidableEq S]
open private widths from Multiflow.Optimization.SupportReduction.DoubleCliqueFullLanePairing

def before (width : Fin M → ℕ) (site : Fin M → S) (b : Fin M) : ℕ :=
  ∑ i : Fin b.val, if site (Fin.castLE b.isLt.le i)=site b then width (Fin.castLE b.isLt.le i) else 0

theorem rank_val (width : Fin M → ℕ) (site : Fin M → S) (t : Token width) :
    (rank width site t).val = before width site t.1+t.2.val := by
  unfold rank
  rw [finSigmaFinEquiv_apply]
  rfl

structure Index (width : Fin M → ℕ) (site : Fin M → S) where
  units : Vector ℕ M
  sites : Vector S M
  offsets : Vector ℕ M
  units_eq (b : Fin M) : units[b.val]=width b
  sites_eq (b : Fin M) : sites[b.val]=site b
  offsets_eq (b : Fin M) : offsets[b.val]=before width site b

/-- Input functions are tabulated before computing the prefixes. At most
M shorter prefix sums are computed, each on already tabulated entries. -/
def index (width : Fin M → ℕ) (site : Fin M → S) : Work (Index width site) :=
  let w := Vector.ofFn width
  let s := Vector.ofFn site
  let p := Vector.ofFn fun i : Fin M => before (fun b : Fin M => w[b.val]) (fun b : Fin M => s[b.val]) i
  ⟨⟨w,s,p,fun i => Vector.getElem_ofFn i.isLt,fun i => Vector.getElem_ofFn i.isLt,
    fun i => by simp [p,w,s]⟩,8*(M+1)^2⟩

namespace Index
variable {width : Fin M → ℕ} {site : Fin M → S} (a : Index width site)

def position (t : Token width) : ℕ := a.offsets[t.1.val]+t.2.val

theorem position_eq (t : Token width) : a.position t=(rank width site t).val := by
  simp [position,rank_val,a.offsets_eq]

private def probe (x : S) (p : ℕ) (b : Fin M) : Option (Token width) :=
  let lo := a.offsets[b.val]
  let len := a.units[b.val]
  if h : a.sites[b.val]=x ∧ lo≤p ∧ p<lo+len then
    some ⟨b,⟨p-lo,by rw [←a.units_eq];omega⟩⟩
  else none

private theorem probe_iff (x : S) (p : ℕ) (b : Fin M) (t : Token width) :
    a.probe x p b=some t ↔ b=t.1 ∧ site t.1=x ∧ (rank width site t).val=p := by
  obtain ⟨j,q⟩ := t
  constructor
  · intro h
    unfold probe at h
    dsimp only at h
    split at h
    next ok =>
      cases h
      simp only [true_and,rank_val,←a.offsets_eq]
      constructor
      · exact (a.sites_eq _).symm.trans ok.1
      · omega
    next => contradiction
  · rintro ⟨rfl,eq,atP⟩
    have inside := q.isLt
    simp only [rank_val,←a.offsets_eq] at atP
    simp only [←a.units_eq] at inside
    have ok : a.sites[b.val]=x ∧ a.offsets[b.val]≤p ∧ p<a.offsets[b.val]+a.units[b.val] :=
      ⟨(a.sites_eq _).trans eq,by omega,by omega⟩
    simp only [probe,dif_pos ok,Option.some.injEq]
    congr 1
    apply Fin.ext
    simp only
    omega

/-- Search the cached interval table without instantiating its individual
copies. A failed lookup is allowed even at an empty site. -/
def lookup (x : S) (p : ℕ) : Option (Token width) :=
  (List.finRange M).findSome? (a.probe x p)

theorem lookup_iff (x : S) (p : ℕ) (t : Token width) :
    a.lookup x p=some t ↔ site t.1=x ∧ (rank width site t).val=p := by
  constructor
  · intro h
    obtain ⟨b,_,found⟩ := List.exists_of_findSome?_eq_some h
    exact ((a.probe_iff x p b t).mp found).2
  · rintro ⟨eq,ranked⟩
    cases h : a.lookup x p with
    | none =>
      obtain absent := List.findSome?_eq_none_iff.mp h t.1 (List.mem_finRange _)
      rw [(a.probe_iff ..).mpr ⟨rfl,eq,ranked⟩] at absent
      contradiction
    | some u =>
      obtain ⟨b,_,hit⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨_,same,rankU⟩ := (a.probe_iff ..).mp hit
      have sites : site u.1=site t.1 := same.trans eq.symm
      have ranks : (rank width site u).val=(rank width site t).val := rankU.trans ranked.symm
      have hEq : atRank width site (site u.1) (rank width site u)=
          atRank width site (site t.1) (rank width site t) := by
        congr 1
        exact (Fin.heq_ext_iff (congrArg (total width site) sites)).2 ranks
      simpa only [atRank_rank] using congrArg some hEq

theorem lookup_at (x : S) (j : Fin (total width site x)) :
    a.lookup x j.val=some (atRank width site x j) :=
  (a.lookup_iff ..).mpr ⟨atRank_site ..,rank_atRank ..⟩

/-- Recover a certified in-range ordinal with a single table scan. -/
def select (x : S) (p : Fin (total width site x)) : Token width :=
  (a.lookup x p.val).get (by rw [a.lookup_at];rfl)

theorem select_eq (x : S) (p : Fin (total width site x)) : a.select x p = atRank width site x p := by
  simp [select,a.lookup_at]

end Index

/-- Enumerate a dependent sum in exactly the physical edge/seed order of
the canonical equivalence, using tabulated widths for runtime indexing. -/
def enumerate (width : Fin M → ℕ) (cached : Fin M → ℕ) (ok : cached=width) :
    Work (List (Token width)) := by
  let a := index cached (fun _ => ())
  let total := ∑ b, cached b
  have bound : total=FullLanePairing.total cached (fun _ => ()) () := by simp [total,FullLanePairing.total]
  let ts := List.ofFn fun j : Fin total => a.value.select () (j.cast bound)
  exact ⟨ok ▸ ts,a.ops+8*(M+1)*(total+1)⟩

theorem enumerate_eq (width : Fin M → ℕ) (cached : Fin M → ℕ) (ok : cached=width) :
    (enumerate width cached ok).value = List.ofFn (@finSigmaFinEquiv M width).symm := by
  subst width
  apply congrArg List.ofFn
  funext j
  let a := (index cached (fun _ => ())).value
  let t := a.select () (Fin.cast (by simp [total]) j)
  change t=(@finSigmaFinEquiv M cached).symm j
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply,finSigmaFinEquiv_apply]
  have h := Index.lookup_at a () (Fin.cast (by simp [total]) j)
  have tr := (a.lookup_iff () j.val t).mp (by simpa only [t,Index.select_eq] using h)
  simpa [rank_val,before] using tr.2

/-- One successor uses a constant-time arrival rank and a single linear
scan of the departure intervals. -/
def successor {width : Fin M → ℕ} {arr dep : Fin M → S}
    (arrival : Index width arr) (departure : Index width dep) (pin : S → Bool) (t : Token width) :
    Option (Token width) :=
  let x := arrival.sites[t.1.val]
  if pin x then none else departure.lookup x (arrival.position t)

theorem successor_eq {width : Fin M → ℕ} {arr dep : Fin M → S}
    (arrival : Index width arr) (departure : Index width dep) (pin : S → Bool) :
    successor arrival departure pin=next width arr dep pin := by
  funext t
  apply Option.ext
  intro u
  simp only [Option.mem_def,successor,arrival.sites_eq,arrival.position_eq]
  cases h : pin (arr t.1) <;>
    simp [h,departure.lookup_iff,next_iff,eq_comm,and_comm]

end Multiflow.DoubleClique.FullLanePairing
