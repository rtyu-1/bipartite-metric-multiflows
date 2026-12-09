import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerCountRead

/-! Physical volumes of the copy lists actually consumed by the corner
readback. The accounting is independent of the pin, the passed color
certificate, and the dual witnesses. -/
namespace Multiflow.DoubleClique.Island.CornerReadWork
open CornerPackets GeneratorAssembly Sewing RawPaths
open private copy_spec from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerCopyRead
open private erase_sum from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
open private partition_sum hit_sum from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m k : ℕ} {G H : Network n m}

def visits (P : List (Route H)) := (P.map fun p => p.steps.length).sum

private theorem hits_length (p : Route H) : (∑ j, hit p j)=p.steps.length := by
  simp_rw [← count_route p]
  have count (xs : List (Fin H.nE)) : (∑ j,xs.count j)=xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.count_cons,Finset.sum_add_distrib,ih,List.length_cons]
      simp
  simpa using count (p.steps.map Prod.fst)

theorem visits_eq_load (hk : 0<k) (ps : Counts H) :
    visits (CornerCopyRead.copies ps) = ∑ e,loadUnits ps e := by
  have all (P : List (Route H)) : visits P=∑ j,(P.map (hit · j)).sum := by
    induction P with
    | nil => simp [visits]
    | cons p qs ih =>
      change p.steps.length + visits qs=_
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,hits_length,ih]
  rw [all]
  exact Finset.sum_congr rfl (fun j _ => (hit_sum _ j).trans ((copy_spec k hk ps).2.1 j))

private theorem nonempty_length (p : Route H) : 0<p.steps.length := by
  apply List.length_pos_iff.mpr
  intro h
  have hw := p.walksTo
  rw [h] at hw
  exact p.distinct (H.terminal_injective hw)

theorem copies_length (P : List (Route H)) : P.length≤visits P := by
  induction P with
  | nil => exact le_rfl
  | cons p ps ih =>
    have := nonempty_length p
    change ps.length+1≤p.steps.length+visits ps
    omega

private theorem rows_le (ps : Counts H) (positive : ∀ a∈ps,0<a.2) :
    ps.length ≤ (CornerCopyRead.copies ps).length := by
  induction ps with
  | nil => exact le_rfl
  | cons z ps ih =>
    have h := positive z List.mem_cons_self
    have t := ih (fun q hq => positive q (.tail _ hq))
    change ps.length+1 ≤ (List.replicate z.2 z.1++CornerCopyRead.copies ps).length
    simp only [List.length_append,List.length_replicate]
    omega

private theorem edge_cap {d : Fin H.nE → ℕ} (hk : 0<k) (ps : Counts H)
    (unit : ∀ j,d j≤1) (fit : Feasible H d (interpret k ps)) (e : Fin H.nE) :
    loadUnits ps e ≤ k := by
  have h := fit.2 e
  rw [load_interpret,div_le_iff₀ (by exact_mod_cast hk : 0<(k:ℝ))] at h
  have le : (d e:ℝ)≤1 := by exact_mod_cast unit e
  exact_mod_cast (show (loadUnits ps e:ℝ)≤k by nlinarith)

/-- The discarded sleeve contributes no child traffic. All surviving old
edges together plus the two active tag slots have total capacity exactly
one more than the parent. -/
theorem corner_visits (hk : 0<k) (c : Fin G.nE → ℕ) (e : Fin G.nE) (one : c e=1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) (ps : Counts (tagNetwork e red blue))
    (fit : Feasible _ (cornerCapacity c e r) (interpret k ps)) :
    visits (CornerCopyRead.copies ps) ≤ k*((∑ j,c j)+1) := by
  let d := cornerCapacity c e r
  have paid (j : Fin (G.nE+4)) : loadUnits ps j ≤ k*d j := by
    have h := fit.2 j
    rw [load_interpret,div_le_iff₀ (by exact_mod_cast hk : 0<(k:ℝ))] at h
    rw [Nat.mul_comm]
    exact_mod_cast h
  have mass : (∑ j,d j)=(∑ j,c j)+1 := by
    rw [Fin.sum_univ_add,← erase_sum e c,one]
    cases r <;> simp [d,cornerCapacity,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_four,
      Nat.add_assoc]
  rw [visits_eq_load hk,←mass,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => paid j)

/-- Every physical occurrence of either active tag is accounted by the
load of that very edge slot, including when parallel edges have the same
ends. -/
theorem active_arms (hk : 0<k) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) (ps : Counts (tagNetwork e red blue))
    (fit : Feasible _ (cornerCapacity c e r) (interpret k ps)) :
    let P := CornerCopyRead.copies ps
    (P.filter fun p => p.uses ((leftActive r).natAdd G.nE)).length+
    (P.filter fun p => p.uses ((rightActive r).natAdd G.nE)).length ≤ 2*k := by
  dsimp only
  let x := (leftActive r).natAdd G.nE
  let y := (rightActive r).natAdd G.nE
  have paid (j : Fin (G.nE+4)) (one : cornerCapacity c e r j=1) : loadUnits ps j≤k := by
    have h := fit.2 j
    rw [load_interpret,div_le_iff₀ (by exact_mod_cast hk : 0<(k:ℝ)),one] at h
    exact_mod_cast (show (loadUnits ps j:ℝ)≤k by simpa using h)
  rw [(copy_spec k hk ps).2.1 x,(copy_spec k hk ps).2.1 y,two_mul]
  exact Nat.add_le_add
    (paid x (by cases r <;> simp [x,leftActive,cornerCapacity,Fin.addCases_right]))
    (paid y (by cases r <;> simp [y,rightActive,cornerCapacity,Fin.addCases_right]))

theorem partition_visits (P : List (Route H)) (x y : Fin H.nE)
    (exclusive : ∀ p ∈ P,p.uses x=true → p.uses y=false) :
    visits (P.filter (fun p => !p.uses x && !p.uses y)) +
    visits (P.filter (fun p => p.uses x)) + visits (P.filter (fun p => p.uses y)) = visits P :=
  (partition_sum P x y exclusive (fun p => p.steps.length)).symm

private theorem walk_length {a b} (w : Walk G a b) : w.steps.length=w.price (fun _ => 1) := by
  induction w with
  | nil => rfl
  | cons e h w ih => simp [Walk.steps,Walk.price,ih,Nat.add_comm]

private theorem retained_le (xs : List (Fin (G.nE+4) × Fin G.nV)) :
    originalTagPrice G (fun _ => 1) xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons z xs ih =>
    have weight : Fin.addCases (fun _ : Fin G.nE => 1) (fun _ : Fin 4 => 0) z.1 ≤ (1:ℕ) :=
      Fin.addCases (fun i => by simp) (fun j => by simp) z.1
    change _ + originalTagPrice G (fun _ => 1) xs ≤ xs.length+1
    exact (Nat.add_le_add weight ih).trans_eq (Nat.add_comm ..)

/-- Number of old steps handed to loop erasure in the straight branch. -/
theorem plain_steps {e : Fin G.nE} {red : Bool → Fin n} {blue : Bool → Fin m}
    (p : Route (tagNetwork e red blue))
    (old : ∀ j : Fin 4,j.natAdd G.nE ∉ p.steps.map Prod.fst) :
    (CornerWalkRead.plain p old).val.steps.length ≤ p.steps.length := by
  rw [walk_length,(CornerWalkRead.plain p old).property]
  exact retained_le _

/-- A zipped pair restores one sleeve edge between the two retained arms. -/
theorem joined_steps {e : Fin G.nE} {red : Bool → Fin n} {blue : Bool → Fin m} {color}
    {p : Bool → Route (tagNetwork e red blue)} (j : CornerWalkRead.Joined p color) :
    j.walk.steps.length ≤ (p false).steps.length+1+(p true).steps.length := by
  rw [walk_length,j.price]
  exact Nat.add_le_add (Nat.add_le_add_right (retained_le _) 1) (retained_le _)

/-- Charge child-row visits, route copies, the three membership filters,
the visited-vertex table per packet, old-arm reversal, terminal scans,
and one possible restored edge per matched pair. The charge uses the
actual length of each side list. -/
def measure (ps : Counts H) (x y : Fin H.nE) : ℕ :=
  let P := CornerCopyRead.copies ps
  let L := P.filter fun p => p.uses x
  let R := P.filter fun p => p.uses y
  ps.length+(H.nV+1)*P.length+
    (4*H.nV+n+m+16)*(visits P+min L.length R.length)+L.length+R.length

private structure Totals where
  rows : ℕ
  copies : ℕ
  steps : ℕ
  left : ℕ
  right : ℕ

private def totals (x y : Fin H.nE) : Counts H → Totals
  | [] => ⟨0,0,0,0,0⟩
  | (p,z)::ps =>
    let tail := totals x y ps
    ⟨tail.rows+1,z+tail.copies,z*p.steps.length+tail.steps,
     (if p.uses x then z else 0)+tail.left,(if p.uses y then z else 0)+tail.right⟩

/-- Numerical ledger for the physical reader. It makes one pass through
the weighted rows and never materializes an additional copy of a path. -/
def measureCounts (ps : Counts H) (x y : Fin H.nE) : ℕ :=
  let t := totals x y ps
  t.rows+(H.nV+1)*t.copies+
    (4*H.nV+n+m+16)*(t.steps+min t.left t.right)+t.left+t.right

theorem measureCounts_eq (ps : Counts H) (x y : Fin H.nE) :
    measureCounts ps x y=measure ps x y := by
  have spec (s : Counts H) :
      totals x y s=⟨s.length,(CornerCopyRead.copies s).length,visits (CornerCopyRead.copies s),
        ((CornerCopyRead.copies s).filter fun p => p.uses x).length,
        ((CornerCopyRead.copies s).filter fun p => p.uses y).length⟩ := by
    induction s with
    | nil => rfl
    | cons z s ih =>
      rcases z with ⟨p,z⟩
      have pp : CornerCopyRead.copies ((p,z)::s)=List.replicate z p++CornerCopyRead.copies s := rfl
      cases hx : p.uses x <;> cases hy : p.uses y <;>
        simp [totals,ih,pp,visits,List.filter_append,hx,hy,Nat.mul_comm]
  simp only [measureCounts,spec,measure]

theorem measure_le (hk : 0<k) (ps : Counts H) (x y : Fin H.nE) {d : Fin H.nE → ℕ}
    (positive : ∀ a∈ps,0<a.2) (unit : ∀ j,d j≤1) (fit : Feasible H d (interpret k ps)) :
    measure ps x y ≤ (H.nV+2)*(k*H.nE)+(4*H.nV+n+m+16)*(k*H.nE+k)+2*k := by
  let P := CornerCopyRead.copies ps
  have mass : visits P ≤ k*H.nE := by
    rw [visits_eq_load hk]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => edge_cap hk ps unit fit j)
  have nr := (copies_length P).trans mass
  have rows := (rows_le ps positive).trans nr
  have side (j) : (P.filter fun p => p.uses j).length ≤ k :=
    ((copy_spec k hk ps).2.1 j).le.trans (edge_cap hk ps unit fit j)
  have la := side x
  have ra := side y
  have extra := (Nat.min_le_left (P.filter fun p => p.uses x).length
    (P.filter fun p => p.uses y).length).trans la
  have a := Nat.mul_le_mul_left (H.nV+1) nr
  have b := Nat.mul_le_mul_left (4*H.nV+n+m+16) (Nat.add_le_add mass extra)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add rows a) b) la) ra).trans_eq
    (by ring)


theorem measureCounts_le (hk : 0<k) (ps : Counts H) (x y : Fin H.nE) {d : Fin H.nE → ℕ}
    (positive : ∀ a∈ps,0<a.2) (unit : ∀ j,d j≤1) (fit : Feasible H d (interpret k ps)) :
    measureCounts ps x y ≤ (H.nV+2)*(k*H.nE)+(4*H.nV+n+m+16)*(k*H.nE+k)+2*k :=
  (measureCounts_eq ps x y).le.trans (measure_le hk ps x y positive unit fit)

end Multiflow.DoubleClique.Island.CornerReadWork
