import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Read a decomposed rational coordinate flow on physical edge IDs.
Paths between true terminals contribute their original reward. An ordinary
endpoint costs at most one unit of lost reward per unit of imbalance. -/
namespace Multiflow.DoubleClique.CoordinateStock
open OptimizedPricing OptimizedPricing.SparseNewton.Prepared
open private sign from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedPricing
variable {n m : ℕ} {G : Network n m}

/-- A weighted path segment after splitting a coordinate-flow decomposition
at true terminals. Its endpoints may still be ordinary sources or sinks. -/
structure Strand (G : Network n m) where
  axis : Coordinate n m
  mass : ℚ
  nonneg : 0 ≤ mass
  src : Fin G.nV
  dst : Fin G.nV
  different : src ≠ dst
  steps : List (Fin G.nE × Fin G.nV)
  walk : G.WalksTo src steps dst
  simple : (src :: steps.map Prod.snd).Nodup
  interior : ∀ v ∈ (steps.map Prod.snd).dropLast, ∀ t, v ≠ G.terminal t

private def readOwners (p : Strand G) (s t : Option (Terminal n m))
    (hs : ∀ a, s = some a → G.terminal a = p.src)
    (ht : ∀ a, t = some a → G.terminal a = p.dst) : Option (Route G × ℚ) :=
  match s,t with
  | some a,some b =>
    let r : Route G := {
      src := a
      dst := b
      distinct := fun eq => p.different ((hs a rfl).symm.trans ((congrArg G.terminal eq).trans (ht b rfl)))
      steps := p.steps
      walksTo := by simpa [hs a rfl,ht b rfl] using p.walk
      simple := by simpa [hs a rfl] using p.simple
      interior := p.interior }
    some (r,p.mass)
  | _,_ => none

/-- Reuse the input LP's vertex-owner table when emitting true terminal rows. -/
def read (p : Strand G) : Option (Route G × ℚ) :=
  readOwners p (owners G)[p.src.val] (owners G)[p.dst.val]
    (fun a h => (owner_some G p.src a).mp h) (fun a h => (owner_some G p.dst a).mp h)

def rows (xs : List (Strand G)) := xs.filterMap read

private def κ (i : Coordinate n m) : Option (Terminal n m) → ℚ
  | none => 0
  | some t => (terminalValue i t : ℚ)

private theorem unit_score (i : Coordinate n m) (t : Terminal n m) :
    -1 ≤ κ i (some t) ∧ κ i (some t) ≤ 1 := by
  rcases i with _ | (b|b) <;> cases t <;> simp only [κ,terminalValue,sign] <;>
    (try split_ifs) <;> norm_num

/-- Only terminal endpoints of the coordinate strands enter the signed LP reward. -/
def profit (p : Strand G) : ℚ :=
  (κ p.axis (owners G)[p.dst.val] - κ p.axis (owners G)[p.src.val]) * p.mass

def ordinaryEnd (G : Network n m) (v : Fin G.nV) (q : ℚ) : ℚ :=
  if (owners G)[v.val] = none then q else 0

private def leak (p : Strand G) := ordinaryEnd G p.src p.mass + ordinaryEnd G p.dst p.mass

def reward (r : Route G × ℚ) : ℚ := dist r.1.src r.1.dst * r.2

private theorem owner_price (p : Strand G) (s t : Option (Terminal n m))
    (hs : ∀ a, s = some a → G.terminal a = p.src)
    (ht : ∀ a, t = some a → G.terminal a = p.dst) :
    (κ p.axis t - κ p.axis s) * p.mass ≤ ((readOwners p s t hs ht).map reward).getD 0 +
      (if s = none then p.mass else 0) + (if t = none then p.mass else 0) := by
  cases s with
  | none =>
    cases t with
    | none => simpa [κ,readOwners] using add_nonneg p.nonneg p.nonneg
    | some t =>
      simpa [readOwners,κ] using mul_le_mul_of_nonneg_right (unit_score p.axis t).2 p.nonneg
  | some s =>
    cases t with
    | none =>
      have h : -κ p.axis (some s) ≤ 1 := by linarith [(unit_score p.axis s).1]
      simpa [readOwners,κ] using mul_le_mul_of_nonneg_right h p.nonneg
    | some t =>
      have h : terminalValue p.axis t - terminalValue p.axis s ≤ (dist s t : ℤ) :=
        (le_abs_self _).trans (by simpa [abs_sub_comm] using terminalValue_le p.axis s t)
      have rat : (terminalValue p.axis t : ℚ) - (terminalValue p.axis s : ℚ) ≤ (dist s t : ℚ) :=
        by exact_mod_cast h
      simpa [readOwners,reward,κ] using mul_le_mul_of_nonneg_right rat p.nonneg

private theorem price_le (p : Strand G) :
    profit p ≤ ((read p).map reward).getD 0 + leak p := by
  simpa [profit,read,leak,ordinaryEnd,add_assoc] using owner_price p
    (owners G)[p.src.val] (owners G)[p.dst.val]
    (fun a h => (owner_some G p.src a).mp h) (fun a h => (owner_some G p.dst a).mp h)

private theorem list_price (xs : List (Strand G)) :
    (xs.map profit).sum ≤ ((rows xs).map reward).sum + (xs.map leak).sum := by
  induction xs with
  | nil => simp [rows]
  | cons p xs ih =>
    have localPrice := price_le p
    cases hr : read p <;> simp [rows,hr] at ih localPrice ⊢ <;> linarith

def outMass (xs : List (Strand G)) (v : Fin G.nV) : ℚ :=
  (xs.map (fun p => if p.src = v then p.mass else 0)).sum

def inMass (xs : List (Strand G)) (v : Fin G.nV) : ℚ :=
  (xs.map (fun p => if p.dst = v then p.mass else 0)).sum

private theorem total_ends (xs : List (Strand G)) : (xs.map leak).sum =
    ∑ v, ordinaryEnd G v (outMass xs v + inMass xs v) := by
  classical
  induction xs with
  | nil => simp [inMass,outMass,ordinaryEnd]
  | cons p xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    have distribute (v : Fin G.nV) : ordinaryEnd G v (outMass (p::xs) v + inMass (p::xs) v) =
        (if v = p.src then ordinaryEnd G p.src p.mass else 0) +
        (if v = p.dst then ordinaryEnd G p.dst p.mass else 0) + ordinaryEnd G v (outMass xs v + inMass xs v) := by
      have out : outMass (p::xs) v = (if p.src = v then p.mass else 0) + outMass xs v := rfl
      have inc : inMass (p::xs) v = (if p.dst = v then p.mass else 0) + inMass xs v := rfl
      rw [out,inc]
      by_cases a : v = p.src
      · subst v
        have b := p.different
        by_cases own : (owners G)[p.src.val] = none <;>
          (simp [ordinaryEnd,own,b,Ne.symm b]; try ring)
      · by_cases b : v = p.dst
        · subst v
          by_cases own : (owners G)[p.dst.val] = none <;>
            (simp [ordinaryEnd,own,a,Ne.symm a]; try ring)
        · simp [a,Ne.symm a,b,Ne.symm b]
    simp_rw [distribute]
    simp [Finset.sum_add_distrib,leak,add_assoc]

/-- The endpoints used by an excess-to-deficit decomposition have only
one sign per ordinary vertex, separately for each coordinate flow. -/
def OneSided (xs : List (Strand G)) : Prop :=
  ∀ v, (owners G)[v.val] = none → outMass xs v = 0 ∨ inMass xs v = 0

/-- The signed terminal objective is recovered up to the sum of absolute
ordinary imbalances, with all retained rows on the original physical graph. -/
theorem reward_and_imbalance (xs : List (Strand G)) (sameSign : OneSided xs) :
    (xs.map profit).sum ≤ ((rows xs).map reward).sum +
      ∑ v, ordinaryEnd G v |outMass xs v - inMass xs v| := by
  have h := list_price xs
  rw [total_ends] at h
  apply h.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : (owners G)[v.val] = none
  · have ho : 0 ≤ outMass xs v := List.sum_nonneg (fun z hz => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
      split <;> first | exact p.nonneg | rfl)
    have hi : 0 ≤ inMass xs v := List.sum_nonneg (fun z hz => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
      split <;> first | exact p.nonneg | rfl)
    rcases sameSign v hv with h|h
    · simp [ordinaryEnd,hv,h,abs_of_nonneg hi]
    · simp [ordinaryEnd,hv,h,abs_of_nonneg ho]
  · simp [ordinaryEnd,hv]

def edgeUse (p : Strand G) (e : Fin G.nE) : ℚ :=
  if (p.steps.map Prod.fst).contains e then p.mass else 0

private theorem read_some (p : Strand G) {r : Route G × ℚ} (h : read p = some r) :
    r.1.steps = p.steps ∧ r.2 = p.mass := by
  unfold read readOwners at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  · contradiction

def use (r : Route G × ℚ) (e : Fin G.nE) : ℚ := if r.1.uses e then r.2 else 0

theorem rows_load (xs : List (Strand G)) (e : Fin G.nE) :
    ((rows xs).map (fun r => use r e)).sum ≤ (xs.map (fun p => edgeUse p e)).sum := by
  induction xs with
  | nil => simp [rows]
  | cons p xs ih =>
    cases h : read p with
    | none =>
      have nn : 0 ≤ edgeUse p e := by unfold edgeUse; split <;> first | exact p.nonneg | rfl
      simpa [rows,h] using add_le_add nn ih
    | some r =>
      obtain ⟨steps,mass⟩ := read_some p h
      have same : use r e = edgeUse p e := by simp [use,edgeUse,Route.uses,steps,mass]
      simpa [rows,h,same] using add_le_add_left ih (edgeUse p e)

def stock (xs : List (Strand G)) : Stock G := (rows xs).map fun r => (r.1,(r.2 : ℝ))

theorem stock_length (xs : List (Strand G)) : (stock xs).length ≤ xs.length := by
  simpa [stock,rows] using List.length_filterMap_le read xs

theorem rows_nonneg (xs : List (Strand G)) : ∀ r ∈ rows xs, 0 ≤ r.2 := by
  intro r hr
  obtain ⟨p,_,hp⟩ := List.mem_filterMap.mp hr
  rw [(read_some p hp).2]
  exact p.nonneg

theorem rows_length_le (xs : List (Strand G)) : (rows xs).length ≤ xs.length :=
  List.length_filterMap_le read xs

theorem stock_load (xs : List (Strand G)) (e : Fin G.nE) :
    load (stock xs) e ≤ ((xs.map (fun p => edgeUse p e)).sum : ℚ) := by
  have eq : load (stock xs) e = (((rows xs).map (fun r => use r e)).sum : ℚ) := by
    simp only [stock,load,List.map_map,Rat.cast_list_sum,List.map_map,use]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    dsimp only [Function.comp_apply]
    split <;> simp_all
  rw [eq]
  exact_mod_cast rows_load xs e

theorem feasible_stock (xs : List (Strand G)) (c : Fin G.nE → ℕ)
    (cap : ∀ e, (xs.map (fun p => edgeUse p e)).sum ≤ (c e : ℚ)) : Feasible G c (stock xs) := by
  constructor
  · intro a h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    change 0 ≤ (r.2 : ℝ)
    exact_mod_cast rows_nonneg xs r hr
  · intro e
    exact (stock_load xs e).trans (by exact_mod_cast cap e)

theorem stock_value (xs : List (Strand G)) : value (stock xs) = (((rows xs).map reward).sum : ℚ) := by
  simp [stock,value,reward,List.map_map,Function.comp_def,Rat.cast_list_sum]

theorem stock_profit (xs : List (Strand G)) (sameSign : OneSided xs) :
    (((xs.map profit).sum - ∑ v, ordinaryEnd G v |outMass xs v - inMass xs v| : ℚ) : ℝ) ≤
      value (stock xs) := by
  rw [stock_value]
  exact_mod_cast (sub_le_iff_le_add.mpr (reward_and_imbalance xs sameSign))

end Multiflow.DoubleClique.CoordinateStock
