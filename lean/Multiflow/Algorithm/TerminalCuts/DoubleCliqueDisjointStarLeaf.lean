import Multiflow.Complexity.Recursion.DoubleCliqueEmptyBridgeRead

/-! Physical grid readout when the positive supply edges consist of
terminal-to-terminal slots and independent ordinary stars. A three-arm
star uses the half triangle, while a four-arm star picks the largest of
the three pair sums on its actual terminal labels. -/
namespace Multiflow.DoubleClique.Island.DisjointStarLeaf
open GeneratorAssembly RawPaths EmptyBridgeRead
open Multiflow.AlgorithmArithmeticCG (Work)
open private Roots Arm Arm.root Arm.center Parts Parts.interior Parts.arms Parts.direct classify shore pair Short appendShort pair_bound shore_bound classify_bound
  from Multiflow.Complexity.Recursion.DoubleCliqueEmptyBridgeRead
variable {n m k : ℕ} {G : Network n m}

private def reward (owners : Roots G) (a b : Arm G) : ℕ :=
  match owners[(Arm.root a).val],owners[(Arm.root b).val] with
  | some u,some v => dist u v
  | _,_ => 0

private def best (a b c : ℕ) : Fin 3 := if b≤a && c≤a then 0 else if c≤b then 1 else 2

private def four (owners : Roots G) (k : ℕ) (a b c d : Arm G) : List Record :=
  match best (reward owners a b+reward owners c d) (reward owners a c+reward owners b d)
      (reward owners a d+reward owners b c) with
  | 0 => pair k a b++pair k c d
  | 1 => pair k a c++pair k b d
  | 2 => pair k a d++pair k b c

private def localRows (owners : Roots G) (k : ℕ) (xs : List (Arm G)) : Option (List Record) :=
  match xs with
  | [a,b,c,d] => some (four owners k a b c d)
  | _ => shore k xs

private def blocks (owners : Roots G) (k : ℕ) (arms : List (Arm G)) :
    List (Fin G.nV) → Option (List Record)
  | [] => some []
  | v::vs => do
    let rs ← localRows owners k (arms.filter (fun a => Arm.center a==v))
    let tail ← blocks owners k arms vs
    return rs++tail

private def build (owners : Roots G) (k : ℕ) (p : Parts G) : Option (List Record) :=
  if (Parts.interior p).isEmpty then
    (blocks owners k (Parts.arms p) (List.finRange G.nV)).map (Parts.direct p++·)
  else none

def candidates (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) : Option (List Record) :=
  let owners := OptimizedPricing.SparseNewton.Prepared.owners G
  build owners k (classify c k owners (List.finRange G.nE))

private theorem four_bound (owners : Roots G) (k : ℕ) (a b c d : Arm G) :
    (four owners k a b c d).length ≤ 3 ∧ Short (four owners k a b c d) := by
  have two (i j l u : Arm G) : (pair k i j++pair k l u).length≤3 ∧ Short (pair k i j++pair k l u) :=
    ⟨by rw [List.length_append];have := (pair_bound k i j).1;have := (pair_bound k l u).1;omega,
      appendShort (pair_bound k i j).2 (pair_bound k l u).2⟩
  unfold four
  split <;> apply two

private theorem blocks_bound (owners : Roots G) (k : ℕ) (arms : List (Arm G)) (vs : List (Fin G.nV))
    {rs} (found : blocks owners k arms vs = some rs) : rs.length≤3*vs.length ∧ Short rs := by
  have one (xs : List (Arm G)) {out} (h : localRows owners k xs = some out) :
      out.length≤3 ∧ Short out := by
    unfold localRows at h
    split at h
    · cases h; exact four_bound .. 
    · exact shore_bound k xs h
  induction vs generalizing rs with
  | nil => cases found;exact ⟨by simp,by simp [Short]⟩
  | cons v vs ih =>
    simp only [blocks] at found
    cases h : localRows owners k (arms.filter fun a => Arm.center a==v) <;>
      simp only [h,Option.bind_none,Option.bind_some,bind,pure,reduceCtorEq] at found
    next => contradiction
    next head =>
      cases t : blocks owners k arms vs <;>
        simp only [t,Option.bind_none,Option.bind_some,reduceCtorEq] at found
      next => contradiction
      next tail =>
        cases found
        obtain ⟨sz,sh⟩ := one _ h
        obtain ⟨tz,th⟩ := ih t
        exact ⟨by rw [List.length_append,List.length_cons,Nat.mul_succ];omega,appendShort sh th⟩

theorem candidates_bound (c : Fin G.nE→ℕ) (k : ℕ) {rs}
    (found : candidates G c k=some rs) : rs.length≤G.nE+3*G.nV ∧ Short rs := by
  let owners := OptimizedPricing.SparseNewton.Prepared.owners G
  let p := classify c k owners (List.finRange G.nE)
  have d := classify_bound c k owners (List.finRange G.nE)
  change (Parts.direct p).length≤(List.finRange G.nE).length ∧ Short (Parts.direct p) at d
  rw [List.length_finRange] at d
  change build owners k p=some rs at found
  unfold build at found
  split at found <;> try contradiction
  obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨sz,sh⟩ := blocks_bound _ _ _ _ ht
  rw [List.length_finRange] at sz
  exact ⟨by rw [List.length_append];omega,appendShort d.2 sh⟩

private def checked (hk : 0<k) (c : Fin G.nE→ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J) (ps : Counts G) :
    Option {p : Counts G // Optimal G c (interpret k p)} := by
  if fit : checkCapacity c k ps=true then
    if eq : 2*rewardUnits ps=base*k then
      refine some ⟨ps,(checkCapacity_sound c k ps fit).1,fun F hF => ?_⟩
      obtain ⟨J,best⟩ := existsOpt
      apply (best.2 F hF).trans_eq
      rw [value_interpret,eq_div_iff (by exact_mod_cast hk.ne' : (k:ℝ)≠0)]
      have h : (2:ℝ)*(rewardUnits ps:ℝ)=(base:ℝ)*k := by exact_mod_cast eq
      rw [attained J best] at h
      nlinarith
    else exact none
  else exact none

def attempt (hk : 0<k) (c : Fin G.nE→ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :
    Work (Option {p : Counts G // Optimal G c (interpret k p)}) :=
  let tab := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  let start := tab.ops+12*G.nE+(4*G.nE+32)*(G.nV+1)
  match build tab.value k (classify c k tab.value (List.finRange G.nE)) with
  | none => ⟨none,start⟩
  | some rs =>
    let parse := RawParseWork.parseWithWork G rs
    match parse.value with
    | none => ⟨none,start+parse.ops⟩
    | some ps => ⟨checked hk c base existsOpt attained ps,start+parse.ops+(6*G.nE+4)*(rs.length+1)⟩

open private checksBound sum_le from Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork

theorem attempt_work (hk : 0<k) (c : Fin G.nE→ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :
    (attempt hk c base existsOpt attained).ops ≤
      G.nV*(n+m)+12*G.nE+(4*G.nE+32)*(G.nV+1)+(n+m+(G.nE+3*G.nV)*(40+8*(n+m)))+
        (6*G.nE+4)*(G.nE+3*G.nV+1) := by
  let tab := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  have start := OptimizedPricing.SparseNewton.Prepared.owner_table_ops G
  change tab.ops≤G.nV*(n+m) at start
  unfold attempt
  dsimp only
  split
  · change tab.ops+12*G.nE+(4*G.nE+32)*(G.nV+1) ≤ _
    omega
  · next rs hit =>
    obtain ⟨len,short⟩ := candidates_bound c k (show candidates G c k=some rs from hit)
    have parsed : (RawParseWork.parseWithWork G rs).ops≤n+m+(G.nE+3*G.nV)*(40+8*(n+m)) := by
      apply (RawParseWork.parse_spec G rs).2.trans (Nat.add_le_add_left _ _)
      apply (sum_le _ (40+8*(n+m)) rs ?_).trans (Nat.mul_le_mul_right _ len)
      intro r h
      have small := short r h
      have ds : r.edges.length=0 ∨ r.edges.length=1 ∨ r.edges.length=2 := by omega
      rcases ds with sz|sz|sz <;> simp [RawParseWork.rowBound,checksBound,sz] <;> omega
    have extra := Nat.mul_le_mul_left (6*G.nE+4) (Nat.add_le_add_right len 1)
    split
    · change tab.ops+12*G.nE+(4*G.nE+32)*(G.nV+1)+(RawParseWork.parseWithWork G rs).ops≤_
      omega
    · change tab.ops+12*G.nE+(4*G.nE+32)*(G.nV+1)+(RawParseWork.parseWithWork G rs).ops+(6*G.nE+4)*(rs.length+1)≤_
      omega

def orElse (hk : 0<k) (c : Fin G.nE→ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (fallback : Unit → {ps : Counts G // Optimal G c (interpret k ps)}) :
    {ps : Counts G // Optimal G c (interpret k ps)} :=
  (attempt hk c base existsOpt attained).value.elim (fun _ => fallback ()) (fun hit _ => hit) ()

end Multiflow.DoubleClique.Island.DisjointStarLeaf
