import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourOpposite

/-! The four possible turns at a full mixed gate, measured in one
actual stock. Both zero-price ports are full and the two unmatched
turn masses agree. -/
namespace Multiflow.DoubleClique.Island.PriceFour.Mixed
noncomputable section
open scoped Classical
open Finset CenterSplit
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

abbrev Mask := Fin 4 → Bool

def mark (P : Ports G) (p : Route G) : Mask := fun i => p.uses (P.edge i)
def single (x : Mask) (i : Fin 4) : ℝ := if x i then 1 else 0
def double (x : Mask) (i j : Fin 4) : ℝ := if x i && x j then 1 else 0
def mass (F : Stock G) (P : Ports G) (i j : Fin 4) : ℝ := bill F (fun p => double (mark P p) i j)
def lower (x : Mask) : ℝ := single x 1 + single x 3
def upper (x : Mask) : ℝ := single x 0 + single x 2
def shape (x : Mask) : Prop :=
  (∀ k, x k = false) ∨ ∃ i j : Fin 4, i ≠ j ∧ ∀ k, x k = true ↔ k=i ∨ k=j

private theorem real_shape (D : FourFork G c v) (one : ∀ e, c e=1) (p : Route G) : shape (mark (ports D) p) := by
  let P := ports D
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm with out|⟨i,j,ne,⟨T⟩⟩
  · left
    intro k
    cases h : p.uses (P.edge k)
    · exact h
    · exact False.elim (out _ (List.contains_iff_mem.mp h) ⟨k,rfl⟩)
  · exact Or.inr ⟨i,j,ne,fun k => use_iff (D.arm.injective.comp slot_bijective.1) p T k⟩

theorem bill_mono_on (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2) (a b : Route G → ℝ)
    (rows : ∀ z ∈ F, 0<z.2 → a z.1 ≤ b z.1) : bill F a ≤ bill F b := by
  induction F with
  | nil => rfl
  | cons z F ih =>
    have nz := nn z List.mem_cons_self
    have first : z.2*a z.1 ≤ z.2*b z.1 := by
      rcases nz.eq_or_lt with eq|pos
      · simp [←eq]
      · exact mul_le_mul_of_nonneg_left (rows z List.mem_cons_self pos) pos.le
    exact add_le_add first (ih (fun t m => nn t (.tail _ m)) (fun t m => rows t (.tail _ m)))

private theorem equal_on (F : Stock G) (nn : ∀ z ∈ F, 0≤z.2) (a b : Route G → ℝ)
    (rows : ∀ z ∈ F, 0<z.2 → a z.1 ≤ b z.1) (le : bill F b ≤ bill F a) :
    ∀ z ∈ F, 0<z.2 → a z.1 = b z.1 := by
  induction F with
  | nil => simp
  | cons z F ih =>
    have nTail (t) (m : t ∈ F) := nn t (List.mem_cons_of_mem z m)
    have rTail (t) (m : t ∈ F) := rows t (List.mem_cons_of_mem z m)
    have tBound := bill_mono_on F nTail a b rTail
    have head := nn z List.mem_cons_self
    have headLe : z.2*a z.1 ≤ z.2*b z.1 := by
      rcases head.eq_or_lt with eq|p
      · simp [←eq]
      · exact mul_le_mul_of_nonneg_left (rows z List.mem_cons_self p) p.le
    change z.2*b z.1 + bill F b ≤ z.2*a z.1 + bill F a at le
    intro t mem p
    rcases List.mem_cons.mp mem with rfl|mem
    · exact mul_left_cancel₀ p.ne' (by linarith only [headLe,le,tBound] : t.2*a t.1 = t.2*b t.1)
    · exact ih nTail rTail (by linarith only [le,headLe]) t mem p

private theorem bit_le (x : Mask) (form : shape x) (no : ¬(x 0=true ∧ x 2=true)) :
    upper x ≤ lower x := by
  have tab : ∀ y : Mask, shape y → ¬(y 0=true ∧ y 2=true) →
      (if y 0 then 1 else 0 : ℕ)+(if y 2 then 1 else 0) ≤ (if y 1 then 1 else 0)+(if y 3 then 1 else 0) := by
    unfold shape
    decide +kernel
  simpa only [upper,lower,single,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    (Nat.cast_le.mpr (tab x form no) : ((_ : ℕ):ℝ) ≤ _)

def crossed (x : Mask) : Prop :=
  (∀ k, x k = false) ∨
    ((x 0 = !x 2) ∧ (x 1 = !x 3))

private theorem equal_bits (x : Mask) (form : shape x) (eq : upper x = lower x) : crossed x := by
  have count : (if x 0 then 1 else 0 : ℕ)+(if x 2 then 1 else 0) = (if x 1 then 1 else 0)+(if x 3 then 1 else 0) := by
    dsimp only [upper,lower,single] at eq
    exact_mod_cast eq
  have tab : ∀ y : Mask, shape y →
      (if y 0 then 1 else 0 : ℕ)+(if y 2 then 1 else 0) = (if y 1 then 1 else 0)+(if y 3 then 1 else 0) → crossed y := by
    unfold shape crossed
    decide +kernel
  exact tab x form count

private theorem measure_port (P : Ports G) (F : Stock G) (i : Fin 4) :
    bill F (fun p => single (mark P p) i) = load F (P.edge i) := load_flag F (P.edge i)

structure Marginals (F : Stock G) (P : Ports G) : Prop where
  routing : ∀ z ∈ F, 0<z.2 → crossed (mark P z.1)
  full1 : load F (P.edge 1) = 1
  full3 : load F (P.edge 3) = 1
  row0 : mass F P 0 1 + mass F P 0 3 = 1
  row2 : mass F P 2 1 + mass F P 2 3 = 1
  col1 : mass F P 0 1 + mass F P 2 1 = 1
  col3 : mass F P 0 3 + mass F P 2 3 = 1

/-- Balanced port loads force each positive turn to join one of ports
0,2 to one of 1,3, even when the local capacities are fractional. -/
structure BalancedTurns (F : Stock G) (P : Ports G) : Prop where
  routing : ∀ z ∈ F, 0<z.2 → crossed (mark P z.1)
  balance : load F (P.edge 0) + load F (P.edge 2) = load F (P.edge 1) + load F (P.edge 3)
  row0 : mass F P 0 1 + mass F P 0 3 = load F (P.edge 0)
  row2 : mass F P 2 1 + mass F P 2 3 = load F (P.edge 2)
  col1 : mass F P 0 1 + mass F P 2 1 = load F (P.edge 1)
  col3 : mass F P 0 3 + mass F P 2 3 = load F (P.edge 3)

set_option maxHeartbeats 1000000 in
theorem balanced_turns_of_disjoint (D : FourFork G c v) (one : ∀ e,c e=1) (F : Stock G)
    (feas : Feasible G c F)
    (disjoint : ∀ z∈F, 0<z.2 → ¬(z.1.uses ((ports D).edge 0)=true ∧ z.1.uses ((ports D).edge 2)=true))
    (budget : load F ((ports D).edge 1) + load F ((ports D).edge 3) ≤
      load F ((ports D).edge 0) + load F ((ports D).edge 2)) : BalancedTurns F (ports D) := by
  let P := ports D
  let a := fun p => upper (mark P p)
  let b := fun p => lower (mark P p)
  have rows (z) (mem : z ∈ F) (pos : 0<z.2) : a z.1 ≤ b z.1 := by
    apply bit_le _ (real_shape D one z.1)
    exact disjoint z mem pos
  have cost := bill_mono_on F feas.1 a b rows
  have hA : bill F a = load F (P.edge 0) + load F (P.edge 2) := by
    change bill F (fun p => single (mark P p) 0 + single (mark P p) 2) = _
    rw [bill_add,measure_port,measure_port]
  have hB : bill F b = load F (P.edge 1) + load F (P.edge 3) := by
    change bill F (fun p => single (mark P p) 1 + single (mark P p) 3) = _
    rw [bill_add,measure_port,measure_port]
  have eq := equal_on F feas.1 a b rows (by rwa [hA,hB])
  have crossedP (z) (mem : z ∈ F) (pos : 0<z.2) :=
    equal_bits _ (real_shape D one z.1) (eq z mem pos)
  have measure (k i j : Fin 4) (localEq : ∀ m : Mask, crossed m → single m k = double m k i + double m k j) :
      mass F P k i + mass F P k j = load F (P.edge k) := by
    rw [mass,mass,← bill_add]
    have same (z) (mem : z ∈ F) (pos : 0<z.2) := localEq (mark P z.1) (crossedP z mem pos)
    have lo := bill_mono_on F feas.1 (fun p => single (mark P p) k) (fun p => double (mark P p) k i + double (mark P p) k j) (fun z m h => (same z m h).le)
    have hi := bill_mono_on F feas.1 (fun p => double (mark P p) k i + double (mark P p) k j) (fun p => single (mark P p) k) (fun z m h => (same z m h).ge)
    rw [measure_port] at lo hi
    exact hi.antisymm lo
  have table (k i j : Fin 4) (ok : (k=0 ∨ k=2) ∧ i=1 ∧ j=3 ∨ (k=1 ∨ k=3) ∧ i=0 ∧ j=2) :
      ∀ m : Mask, crossed m → single m k = double m k i + double m k j := by
    intro m hc
    rcases hc with none|⟨m0,m1⟩
    · simp [single,double,none]
    · obtain ⟨hk,rfl,rfl⟩ | ⟨hk,rfl,rfl⟩ := ok <;> rcases hk with rfl|rfl <;>
        cases h : m 2 <;> cases q : m 3 <;> simp [single,double,m0,m1,h,q]
  have sym (k j : Fin 4) : mass F P k j = mass F P j k := by
    unfold mass
    congr 1
    funext p
    simp only [double, Bool.and_comm (mark P p k) (mark P p j)]
  refine ⟨crossedP,by rw [hA,hB] at cost; exact cost.antisymm budget,measure 0 1 3 (table 0 1 3 (by decide)),
    measure 2 1 3 (table 2 1 3 (by decide)),?_,?_⟩
  · rw [sym 0 1,sym 2 1]
    exact measure 1 0 2 (table 1 0 2 (by decide))
  · rw [sym 0 3,sym 2 3]
    exact measure 3 0 2 (table 3 0 2 (by decide))

theorem balanced_turns (D : FourFork G c v) (one : ∀ e,c e=1) (F : Stock G)
    (feas : Feasible G c F) (f : Pinned G) 
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (four : price f ((ports D).edge 0) = 4) (positive : 0 < price f ((ports D).edge 2))
    (budget : load F ((ports D).edge 1) + load F ((ports D).edge 3) ≤
      load F ((ports D).edge 0) + load F ((ports D).edge 2)) : BalancedTurns F (ports D) := by
  apply balanced_turns_of_disjoint D one F feas _ budget
  intro z mem pos
  rintro ⟨hits,also⟩
  have inj := D.arm.injective.comp slot_bijective.1
  have skip := excludes_other_positive f z.1 (inj.ne (show (0:Fin 4) ≠ 2 by decide))
    hits four positive (geo z mem pos)
  exact Bool.noConfusion (also.symm.trans skip)

theorem actual_marginals (D : FourFork G c v) (one : ∀ e,c e=1) (F : Stock G)
    (feas : Feasible G c F) (f : Pinned G) 
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (four : price f ((ports D).edge 0) = 4) (positive : 0 < price f ((ports D).edge 2))
    (first : load F ((ports D).edge 0)=1) (second : load F ((ports D).edge 2)=1) : Marginals F (ports D) := by
  let P := ports D
  have cap (k : Fin 4) : load F (P.edge k) ≤ 1 := by simpa [one] using feas.2 (P.edge k)
  have t := balanced_turns D one F feas f geo four positive (by rw [first,second]; exact add_le_add (cap 1) (cap 3))
  have eq := t.balance
  have hi : load F (P.edge 1) = 1 := by linarith only [first,second,eq,cap 1,cap 3]
  have hj : load F (P.edge 3) = 1 := by linarith only [first,second,eq,cap 1,cap 3]
  exact ⟨t.routing,hi,hj,t.row0.trans first,t.row2.trans second,t.col1.trans hi,t.col3.trans hj⟩

end
end Multiflow.DoubleClique.Island.PriceFour.Mixed
