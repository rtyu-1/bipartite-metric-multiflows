import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerStocks

/-! Two crossed physical routes with opposite-color endpoints pay for
the two new cross-color rewards after exchanging their exterior arms. -/
namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open CenterSplit SplitMetric PriceFour.Mixed
open private d_symm d_triangle from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private walk_bound outside_cost from Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice
open private path_cost turns from Multiflow.Center.Matchings.DoubleCliquePhysicalCornerStocks
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

theorem through_exterior (D : FourFork G c v) (g : Pinned G) (p : Route G) {i j : Fin 4}
    (T : Through (P:=ports D) (s:=G.terminal p.src) (t:=G.terminal p.dst) p.steps i j) :
    d (natural p.src) (atPorts D g i) + d (natural p.dst) (atPorts D g j) ≤ exteriorLength (ports D) g.val p := by
  let P := ports D
  have h := walk_bound g.val T.head T.left
  have k := walk_bound g.val T.tail T.right
  rw [g.property] at h k
  rw [d_symm] at k
  unfold exteriorLength
  rw [T.list_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
    outside_cost P g.val _ T.leftOutside,outside_cost P g.val _ T.rightOutside]
  have zi : toll (ports D) g.val ((ports D).edge i)=0 := if_pos ⟨i,rfl⟩
  have zj : toll (ports D) g.val ((ports D).edge j)=0 := if_pos ⟨j,rfl⟩
  change _ ≤ _
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zi,zj,add_zero,zero_add]
  exact add_le_add h k

theorem physical_ends (D : FourFork G c v) (one : ∀e,c e=1) (g : Pinned G) (p : Route G)
    (i j : Fin 4) (ne : i≠j) (pi : p.uses ((ports D).edge i)=true) (pj : p.uses ((ports D).edge j)=true) :
    ∃ a b : Terminal n m, ((a=p.src ∧ b=p.dst) ∨ (a=p.dst ∧ b=p.src)) ∧
      d (natural a) (atPorts D g i)+d (natural b) (atPorts D g j) ≤ exteriorLength (ports D) g.val p := by
  let P := ports D
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm with none|⟨u,w,uw,⟨T⟩⟩
  · exact (none _ (List.contains_iff_mem.mp pi) ⟨i,rfl⟩).elim
  · have ii := (use_iff inj p T i).mp pi
    have jj := (use_iff inj p T j).mp pj
    have lower := through_exterior D g p T
    rcases ii with rfl|rfl <;> rcases jj with rfl|rfl
    · contradiction
    · exact ⟨p.src,p.dst,Or.inl ⟨rfl,rfl⟩,lower⟩
    · exact ⟨p.dst,p.src,Or.inr ⟨rfl,rfl⟩,by simpa only [add_comm] using lower⟩
    · contradiction

theorem cross_swap (D : FourFork G c v) (one : ∀e,c e=1) (g : Pinned G) (p q : Route G)
    (p0 : p.uses ((ports D).edge 0)=true) (p3 : p.uses ((ports D).edge 3)=true)
    (q2 : q.uses ((ports D).edge 2)=true) (q1 : q.uses ((ports D).edge 1)=true)
    (roots : ∀a∈({p.src,p.dst} : Finset _), ∀b∈({q.src,q.dst} : Finset _), dist a b=1) :
    4 ≤ exteriorLength (ports D) g.val p+exteriorLength (ports D) g.val q+
      d (atPorts D g 0) (atPorts D g 1)+d (atPorts D g 2) (atPorts D g 3) := by
  obtain ⟨a,b,ab,pl⟩ := physical_ends D one g p 0 3 (by decide) p0 p3
  obtain ⟨c,d',cd,ql⟩ := physical_ends D one g q 2 1 (by decide) q2 q1
  have ends (x y : Terminal n m) (i j : Fin 4) (h : dist x y=1) :
      2 ≤ d (natural x) (atPorts D g i)+d (atPorts D g i) (atPorts D g j)+d (natural y) (atPorts D g j) := by
    have tri := d_triangle (natural x) (atPorts D g i) (natural y)
    have aux := d_triangle (atPorts D g i) (atPorts D g j) (natural y)
    rw [d_symm (atPorts D g j) (natural y)] at aux
    have xy : d (natural x) (natural y)=2 := by unfold d; rw [natural_distance,h]; norm_num
    linarith
  have ad := ends a d' 0 1 (roots a (by rcases ab with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp) d'
    (by rcases cd with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp))
  have bc := ends b c 3 2 (roots b (by rcases ab with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp) c
    (by rcases cd with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp))
  rw [d_symm (atPorts D g 3) (atPorts D g 2)] at bc
  linarith only [pl,ql,ad,bc]

theorem matched_path (D : FourFork G c v) (one : ∀e,c e=1) (g : Pinned G) (p : Route G)
    (legal : crossed (mark (ports D) p)) (no03 : ¬(mark (ports D) p 0=true ∧ mark (ports D) p 3=true))
    (no21 : ¬(mark (ports D) p 2=true ∧ mark (ports D) p 1=true)) :
    2*(dist p.src p.dst : ℝ) ≤ exteriorLength (ports D) g.val p +
      double (mark (ports D) p) 0 1*d (atPorts D g 0) (atPorts D g 1) +
      double (mark (ports D) p) 2 3*d (atPorts D g 2) (atPorts D g 3) := by
  have bound := path_cost D one g p legal
  have zero (i j) (no : ¬(mark (ports D) p i=true ∧ mark (ports D) p j=true)) : double (mark (ports D) p) i j=0 := by
    simp [double,no]
  simpa [turns,zero 0 3 no03,zero 2 1 no21,add_assoc] using bound

end
end Multiflow.DoubleClique.Island.PriceThree
