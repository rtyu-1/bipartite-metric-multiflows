import Multiflow.Model.Networks.Model
import Mathlib.Data.List.FinRange

/-! Executable decoding and verification of half-unit paths in original graph coordinates. -/
namespace Multiflow.AlgorithmCertificate

/-- Every step names its physical edge (including its parallel-edge ID) and next vertex. -/
structure RawPath where
  commodity : Commodity
  units : Nat
  steps : List (Nat × Nat)
  deriving Repr, DecidableEq

private def stepsOf (G : Instance) : List (Nat × Nat) → Option (List (Fin G.nE × Fin G.nV))
  | [] => some []
  | (e,v)::rest => if he : e < G.nE then if hv : v < G.nV then
      (stepsOf G rest).map fun tail => (⟨e,he⟩,⟨v,hv⟩)::tail
    else none else none

def walkDec (G : Instance) (v : Fin G.nV) (ss : List (Fin G.nE × Fin G.nV))
    (w : Fin G.nV) : Decidable (G.WalksTo v ss w) :=
  match ss with
  | [] => inferInstanceAs (Decidable (v = w))
  | (e,u)::rest =>
    letI : Decidable (G.Joins e v u) := inferInstanceAs (Decidable (G.edge e = (v,u) ∨ G.edge e = (u,v)))
    letI := walkDec G u rest w
    inferInstanceAs (Decidable (G.Joins e v u ∧ G.WalksTo u rest w))

/-- An unknown ID, wrong endpoint, disconnected step or repeated vertex rejects the row. -/
def RawPath.decode (G : Instance) (r : RawPath) : Option (Route G × Nat) := do
  let ss ← stepsOf G r.steps
  let s := G.source r.commodity
  let t := G.target r.commodity
  letI := walkDec G s ss t
  if hw : G.WalksTo s ss t then
    if hn : (s :: ss.map Prod.snd).Nodup then
      return (⟨r.commodity,ss,hw,hn⟩,r.units)
    else none
  else none

def RawPath.encode {G : Instance} (p : Route G × Nat) : RawPath :=
  ⟨p.1.commodity,p.2,p.1.steps.map fun x => (x.1.val,x.2.val)⟩

private theorem steps_roundtrip (G : Instance) (ss : List (Fin G.nE × Fin G.nV)) :
    stepsOf G (ss.map fun x => (x.1.val,x.2.val)) = some ss := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp [stepsOf,a.1.isLt,a.2.isLt,ih]

theorem RawPath.decode_encode {G : Instance} (p : Route G × Nat) :
    (RawPath.encode p).decode G = some p := by
  obtain ⟨⟨k,ss,hw,hn⟩,n⟩ := p
  simp [RawPath.encode,RawPath.decode,steps_roundtrip,hw,hn]
  simpa using hn

private theorem mem_commodities (k : Commodity) : k ∈ Commodity.all := by
  rcases k with ⟨s,p⟩
  cases s <;> cases p <;> decide

/-- Decode the entire certificate, rejecting the result if any raw row is malformed. -/
private theorem raw_steps {G : Instance} {raw : List (Nat × Nat)} {ss}
    (h : stepsOf G raw=some ss) : ss.map (fun x=>(x.1.val,x.2.val))=raw := by
  induction raw generalizing ss with
  | nil => simp [stepsOf] at h; subst ss; rfl
  | cons x xs ih =>
    obtain ⟨e,v⟩ := x
    simp only [stepsOf] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases hh : stepsOf G xs with
    | none => simp [hh] at h
    | some ts => simp [hh] at h; subst ss; simp [ih hh]

theorem RawPath.encode_decode {G : Instance} {r : RawPath} {p} (ok : r.decode G=some p) :
    RawPath.encode p=r := by
  unfold decode at ok
  cases h : stepsOf G r.steps with
  | none => simp [h] at ok
  | some ss =>
    simp only [h,bind,Option.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    obtain ⟨k,u,raw⟩ := r
    simp only [encode]
    rw [raw_steps h]

def decodePaths (G : Instance) : List RawPath → Option (NatStock G)
  | [] => some []
  | r::rs => do
    let p ← r.decode G
    let tail ← decodePaths G rs
    return p::tail

theorem decodePaths_encode (G : Instance) (F : NatStock G) :
    decodePaths G (F.map RawPath.encode) = some F := by
  induction F with
  | nil => rfl
  | cons p F ih => simp [decodePaths,RawPath.decode_encode,ih]

theorem encode_decodePaths {G : Instance} {rows : List RawPath} {F : NatStock G}
    (h : decodePaths G rows=some F) : F.map RawPath.encode=rows := by
  induction rows generalizing F with
  | nil => simp [decodePaths] at h; subst F; rfl
  | cons r rs ih =>
    cases one : r.decode G with
    | none => simp [decodePaths,one] at h
    | some p =>
      cases rest : decodePaths G rs with
      | none => simp [decodePaths,one,rest] at h
      | some ts => simp [decodePaths,one,rest] at h; subst F; simp [RawPath.encode_decode one,ih rest]

def checkPaths (G : Instance) (rows : List RawPath) : Bool :=
  match decodePaths G rows with
  | none => false
  | some F => Commodity.all.all (fun k => F.amount k == 2 * G.demand k) &&
      (List.finRange G.nE).all (fun e => decide (F.load e ≤ 2 * G.capacity e))

/-- The witness in this soundness statement is the exact decoded raw stock. -/
theorem checkPaths_iff (G : Instance) (rows : List RawPath) : checkPaths G rows = true ↔
    ∃ F, decodePaths G rows = some F ∧ (∀ k, F.amount k = 2 * G.demand k) ∧
      ∀ e, F.load e ≤ 2 * G.capacity e := by
  unfold checkPaths
  cases h : decodePaths G rows with
  | none => simp
  | some F =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
      Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨a,b⟩
      exact ⟨fun k => a k (mem_commodities k),fun e => b e (List.mem_finRange e)⟩
    · rintro ⟨a,b⟩
      exact ⟨fun k _ => a k, fun e _ => b e⟩

theorem checkPaths_sound {G : Instance} {rows : List RawPath} (h : checkPaths G rows = true) :
    G.HalfIntegrallyFeasible := by
  obtain ⟨F,_,bounds⟩ := (checkPaths_iff ..).mp h
  exact ⟨F,bounds⟩

theorem exists_paths_iff (G : Instance) : (∃ rows, checkPaths G rows = true) ↔ G.HalfIntegrallyFeasible := by
  constructor
  · rintro ⟨_,h⟩
    exact checkPaths_sound h
  · rintro ⟨F,ok⟩
    exact ⟨_,(checkPaths_iff ..).mpr ⟨F,decodePaths_encode G F,ok⟩⟩

end Multiflow.AlgorithmCertificate
