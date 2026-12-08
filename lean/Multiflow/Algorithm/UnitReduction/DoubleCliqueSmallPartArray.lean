import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartResources
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartEulerFork
import Mathlib.Algebra.BigOperators.Fin

/-! Local physical query identities for the original-ID small-part driver.
Every pin on the current graph uses the original vertex numbers. -/
namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
open EdgePriceQuery ForkValueScan GeneratorAssembly
open private terminalAt terminalAt_root from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
variable {r : Nat} {G : Network 2 r}

private theorem mapIndex {α β : Type} [AddCommMonoid β] (ps : List α) (f : α → β) :
    (∑ i : Fin ps.length, f (ps.get i)) = (ps.map f).sum := by
  rw [← List.sum_ofFn, ← List.ofFn_get ps, List.map_ofFn,List.ofFn_get]
  rfl

def charge (f : Pinned G) (p : Road G) : Nat := siteDist (f.val p.left) (f.val p.right)

theorem bill_roads (ps : List (Road G)) (f : Pinned G) :
    bill (G := topology G ps) (fun _ => 1) f = (ps.map (charge f)).sum := by
  unfold bill edgeLength
  simp only [Nat.one_mul,Nat.mul_one]
  exact mapIndex ps (charge f)

private def linkFee (label : Fin G.nV → Site 2 r) (p : Road G) :=
  siteDist (label p.left) (label p.right)

private theorem feeEdge (dir : Fin G.nV → Site 2 r) {v} (p : Road G)
    {a : Σ u, Trail G v u} (found : p.atLeft v = some a) :
    linkFee dir p = siteDist (dir v) (dir a.1) := by
  rcases p with ⟨l,w,tree⟩
  unfold Road.atLeft at found
  split at found <;> rename_i h
  · change l=v at h; subst l; obtain rfl := Option.some.inj found; rfl
  split at found <;> rename_i k
  · change w=v at k; subst w; obtain rfl := Option.some.inj found; exact siteDist_symm _ _
  contradiction

private theorem fee_partition (label : Fin G.nV → Site 2 r) (v : Fin G.nV) (rs : List (Road G)) :
    (rs.map (linkFee label)).sum =
    ((rs.filter fun p => p.left != v && p.right != v).map (linkFee label)).sum +
      ((rs.filterMap fun p => p.atLeft v).map fun a => siteDist (label v) (label a.1)).sum := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    cases atv : p.atLeft v with
    | some a =>
      have inside : p.left=v ∨ p.right=v := by
        by_contra! h
        simp [Road.atLeft,h] at atv
      have no : (p.left != v && p.right != v) = false := by rcases inside with h|h <;> simp [h]
      have fee := feeEdge label p atv
      simp [no,atv,ih,fee, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | none =>
      have yes : (p.left != v && p.right != v) = true := by
        by_cases l : p.left=v <;> by_cases w : p.right=v <;> simp_all [Road.atLeft]
      simp [yes,atv,ih,Nat.add_assoc]

private theorem connect_fee (f : Fin G.nV → Site 2 r) {v} (ord : Ordinary G v)
    (a b : Σ u, Trail G v u) :
    ((connect ord a b).map (linkFee f)).sum = siteDist (f a.1) (f b.1) := by
  unfold connect
  split <;> rename_i eq
  · simp [eq,(siteDist_eq_zero _ _).mpr rfl]
  · simp [linkFee]

private theorem equalTables (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat)
    (exactW : ∀ H, ExactValue H (W H)) (a b : List (Road G))
    (push : ∀ f : Pinned G, ∃ g : Pinned G, (b.map (charge g)).sum ≤ (a.map (charge f)).sum)
    (pull : ∀ g : Pinned G, ∃ f : Pinned G, (a.map (charge f)).sum ≤ (b.map (charge g)).sum) :
    W (topology G a) (fun _ => 1) = W (topology G b) (fun _ => 1) := by
  obtain ⟨f,mf,ea⟩ := exactW (topology G a) (fun _ => 1)
  obtain ⟨g,mg,eb⟩ := exactW (topology G b) (fun _ => 1)
  rw [ea,eb,bill_roads,bill_roads]
  obtain ⟨q,left⟩ := pull g
  obtain ⟨p,right⟩ := push f
  have lo := (minimum_iff _ f).mp mf q
  have hi := (minimum_iff _ g).mp mg p
  rw [bill_roads,bill_roads] at lo hi
  exact (lo.trans left).antisymm (hi.trans right)

private def repin (f : Pinned G) {v} (ord : Ordinary G v) (site : Site 2 r) : Pinned G :=
  ⟨fun u => if u=v then site else f.val u,fun t => by simp [Ne.symm (ord t),f.property]⟩

private theorem outside_same (ps : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v)
    (f : Pinned G) (site : Site 2 r) :
    ((ps.filter (fun p => p.left != v && p.right != v)).map (charge (repin f ord site))).sum =
    ((ps.filter (fun p => p.left != v && p.right != v)).map (charge f)).sum := by
  congr 1
  apply List.map_congr_left
  intro a ha
  have h := List.mem_filter.mp ha |>.2
  have both : a.left ≠ v ∧ a.right ≠ v := by simpa using h
  simp [charge,repin,both]

theorem suppress_value (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat)
    (exactW : ∀ H, ExactValue H (W H)) (rs : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v)
    (loops : ∀ p ∈ rs, p.left ≠ p.right) {only}
    (one : options rs v ord = [only]) :
    W (topology G rs) (fun _ => 1) = W (topology G only) (fun _ => 1) := by
  let outside := rs.filter fun p => p.left != v && p.right != v
  have ne (a : Σ u, Trail G v u) (mem : a ∈ rs.filterMap (fun p => p.atLeft v)) : a.1 ≠ v := by
    obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp mem
    have h := loops p hp
    rcases p with ⟨l,w,path⟩
    unfold Road.atLeft at eq
    split at eq <;> rename_i k
    · change l=v at k; subst l; obtain rfl := Option.some.inj eq; exact h.symm
    split at eq <;> rename_i j
    · change w=v at j; subst w; obtain rfl := Option.some.inj eq; exact h
    contradiction
  unfold options at one
  split at one <;> rename_i hs
  · obtain rfl := List.cons.inj one |>.1
    apply equalTables W exactW
    all_goals intro f; use f; have h := fee_partition f.val v rs
    all_goals simp only [hs,List.map_nil,List.sum_nil,Nat.add_zero] at h
    · exact h.ge
    · exact h.le
  · rename_i a b
    obtain rfl := List.cons.inj one |>.1
    have ha := ne a (by rw [hs]; simp)
    have hb := ne b (by rw [hs]; simp)
    have formula (f : Pinned G) :
        (rs.map (charge f)).sum = (outside.map (charge f)).sum +
        siteDist (f.val v) (f.val a.1) + siteDist (f.val v) (f.val b.1) := by
      have h := fee_partition f.val v rs
      simpa [hs,charge,linkFee,outside,Nat.add_assoc] using h
    have childBill (f : Pinned G) : ((outside ++ connect ord a b).map (charge f)).sum =
        (outside.map (charge f)).sum + siteDist (f.val a.1) (f.val b.1) := by
      simp only [List.map_append,List.sum_append]
      exact congrArg _ (connect_fee f.val ord a b)
    apply equalTables W exactW
    · intro f
      refine ⟨f,?_⟩
      rw [childBill,formula,siteDist_symm (f.val v) (f.val a.1)]
      have h := siteDist_triangle (f.val a.1) (f.val v) (f.val b.1)
      omega
    · intro f
      let g := repin f ord (f.val a.1)
      use g
      rw [childBill,formula,show (outside.map (charge g)).sum = _ from outside_same rs v ord f _]
      simp [g,repin,ha,hb,(siteDist_eq_zero _ _).mpr rfl,outside]
  · simp at one
  · simp at one

end Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
