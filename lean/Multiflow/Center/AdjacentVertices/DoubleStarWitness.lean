import Multiflow.Center.AdjacentVertices.DoubleStarWitnessAccounting
import Multiflow.Center.AdjacentVertices.DoubleStarExterior
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! Initial upper bounds for the two-star exterior minimum obtained from
the actual split witnesses at either end of the shared physical edge. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarWitness
open Island Island.ExteriorPrice DoubleStarExterior
open scoped Classical

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}
  {D : FourFork G c v} {E : FourFork G c w}

private theorem from_real {x y : ℤ} (h : (x:ℝ) ≤ (y:ℝ)) : x≤y := by exact_mod_cast h

private theorem touches (D : FourFork G c v) (e : Fin G.nE) (pos : 0<c e) :
    e ∈ D.armSet ↔ (G.edge e).1=v ∨ (G.edge e).2=v := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    rcases D.joined i with k|k
    · exact Or.inl (congrArg Prod.fst k)
    · exact Or.inr (congrArg Prod.snd k)
  · intro h
    obtain ⟨i,rfl⟩ := D.cover e pos h
    exact D.mem_armSet i

theorem outside_is_base (D : FourFork G c v) (E : FourFork G c w) (f : Pinned G) :
    outside D E f = (baseCost c v w f : ℝ) := by
  simp only [outside,baseCost,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases z : c e=0
  · split <;> split <;> simp [z]
  · have ext : exterior G v w e ↔ ¬(e∈D.armSet ∨ e∈E.armSet) := by
      rw [touches D e (Nat.pos_of_ne_zero z),touches E e (Nat.pos_of_ne_zero z)]
      unfold DoubleStarExterior.exterior
      tauto
    by_cases ex : exterior G v w e
    · simp only [if_pos ex,if_neg (ext.mp ex),Nat.cast_mul,lengthOf]
      ring
    · simp only [if_neg ex,if_pos (not_not.mp (mt ext.mpr ex)),Nat.cast_zero]

def baseline (G : Network n m) (c : Fin G.nE → ℕ) : ℤ :=
  2 * (∑ t, (degree G c (G.terminal t) : ℤ))

theorem baseline_eq (G : Network n m) (c : Fin G.nE → ℕ) :
    (baseline G c : ℝ)=2*terminalCeiling G c := by simp [baseline,terminalCeiling]

private theorem lower_than_assignment {d : ℕ} (ports : Fin d → Fin G.nV) (U : Fin d → Site n m)
    (D : FourFork G c v) (E : FourFork G c w) (f : Pinned G) :
    (price c v w ports (baseline G c) U : ℝ) ≤ outside D E f +
      ∑ u, (siteDist (f.val (ports u)) (U u) : ℝ) - 2*terminalCeiling G c := by
  have h := price_le c v w ports (baseline G c) U f
  have hh : (price c v w ports (baseline G c) U : ℝ) ≤ (rowCost c v w ports U f : ℝ) -
      (baseline G c : ℝ) := by exact_mod_cast h
  simpa only [rowCost,Nat.cast_add,Nat.cast_sum,baseline_eq,outside_is_base] using hh

def first (i : Fin 3) (flip : Bool) := if flip then i+2 else i+1
def second (i : Fin 3) (flip : Bool) := if flip then i+1 else i+2

abbrev onePorts (D : FourFork G c v) (i : Fin 3) (flip : Bool)
    (E : FourFork G c w) (j : Fin 3) (rev : Bool) : Fin 4 → Fin G.nV :=
  ![D.neighbor (SingleArm.port (first i flip)),D.neighbor (SingleArm.port (second i flip)),
    E.neighbor (SingleArm.port (first j rev)),E.neighbor (SingleArm.port (second j rev))]

abbrev twoPorts (D : FourFork G c v) (i : Fin 3) (flip : Bool) (E : FourFork G c w) : Fin 3 → Fin G.nV :=
  ![D.neighbor (SingleArm.port (first i flip)),D.neighbor (SingleArm.port (second i flip)),E.neighbor (1,true)]

private theorem other_sum (f : FourPorts → ℝ) (i : Fin 3) (flip : Bool) :
    (∑ t, if t=SingleArm.port i then 0 else f t) =
    f (0,false) + f (SingleArm.port (first i flip)) + f (SingleArm.port (second i flip)) := by
  fin_cases i <;> cases flip <;> simp [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,
    SingleArm.port,first,second] <;> ring

private theorem read_pin {u : Terminal n m} {f : Pinned G} {U : Row n m}
    (h : ∀ k,f.val (D.neighbor k)=fill u U k) (i : Fin 3) : f.val (D.neighbor (SingleArm.port i))=U i := by
  rw [h]
  fin_cases i <;> rfl

private theorem dist_self (x : Site n m) : siteDist x x=0 := (siteDist_eq_zero _ _).2 rfl

section
variable {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV} {D : FourFork B.G B.c v}
  {E : FourFork B.G B.c w} {s : Terminal n m}

private theorem origin_pin (S : SingleArm D s) (U : Row n m) (cost : S.price U = -2) :
    ∃ f : Pinned B.G, (∀ k, f.val (D.neighbor k)=fill s U k) ∧
      2*D.exteriorScore f = 2*terminalCeiling B.G B.c - 2 := by
  let f := minimizingPin D (S.profileOf U)
  have eq := S.cast_price U
  rw [cost] at eq
  change ((-2:ℤ):ℝ) = 2*D.exteriorScore f - 2*terminalCeiling B.G B.c at eq
  refine ⟨f,fun k => congrFun (minimizing_labels D (S.profileOf U)) k,?_⟩
  norm_num at eq
  linarith only [eq]

/-- The three witness rows from the left endpoint, in either ordering
of the outer incidences of each of the two stars. -/
theorem one_one_left (S : SingleArm D s) {t : Terminal n m} (T : SingleArm E t)
    {i j : Fin 3} (J : Shared D E (SingleArm.port i) (SingleArm.port j))
    (flip rev : Bool) (U : Row n m) (seed : S.price U = -2) :
    price B.c v w (onePorts D i flip E j rev) (baseline B.G B.c)
      ![U (first i flip),U (second i flip),U i,U i] ≤ -2 - (siteDist (U i) (natural t) : ℤ) := by
  obtain ⟨f,pin,cost⟩ := origin_pin S U seed
  have fw : f.val w=U i := J.across ▸ read_pin pin i
  have ex := exterior_eq J f
  rw [other_sum (fun k => (siteDist (f.val w) (f.val (E.neighbor k)) : ℝ)) j rev,fw,T.root,f.property] at ex
  have bound := lower_than_assignment (onePorts D i flip E j rev)
    ![U (first i flip),U (second i flip),U i,U i] D E f
  simp only [Fin.sum_univ_four,onePorts,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,read_pin pin,dist_self,
    Nat.cast_zero,zero_add] at bound
  rw [siteDist_symm (f.val (E.neighbor (SingleArm.port (first j rev)))) (U i),
      siteDist_symm (f.val (E.neighbor (SingleArm.port (second j rev)))) (U i)] at bound
  apply from_real
  push_cast
  linarith only [bound,ex,cost]

theorem one_two_left (S : SingleArm D s) (x y : Terminal n m)
    (tx : E.neighbor (0,false) = B.G.terminal x) (ty : E.neighbor (0,true)=B.G.terminal y)
    {i : Fin 3} (J : Shared D E (SingleArm.port i) (1,false)) (flip : Bool)
    (U : Row n m) (seed : S.price U = -2) :
    price B.c v w (twoPorts D i flip E) (baseline B.G B.c) ![U (first i flip),U (second i flip),U i] ≤
      -2 - ((siteDist (U i) (natural x) : ℤ) + siteDist (U i) (natural y)) := by
  obtain ⟨f,pin,cost⟩ := origin_pin S U seed
  have fw : f.val w=U i := J.across ▸ read_pin pin i
  have ex := exterior_eq J f
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,fw,tx,ty,f.property] at ex
  have bound := lower_than_assignment (twoPorts D i flip E) ![U (first i flip),U (second i flip),U i] D E f
  simp only [Fin.sum_univ_three,twoPorts,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,read_pin pin,dist_self,Nat.cast_zero,zero_add] at bound
  rw [siteDist_symm (f.val (E.neighbor (1,true))) (U i)] at bound
  apply from_real
  push_cast
  linarith only [bound,ex,cost]

private theorem swap_prices (i j : Fin 3) (l r : Bool) (x y p q : Site n m) :
    price B.c v w (onePorts D i l E j r) (baseline B.G B.c) ![p,q,x,y] ≤
      price B.c w v (onePorts E j r D i l) (baseline B.G B.c) ![x,y,p,q] := by
  obtain ⟨f,best⟩ := attained B.c w v (onePorts E j r D i l) (baseline B.G B.c) ![x,y,p,q]
  refine (price_le B.c v w (onePorts D i l E j r) (baseline B.G B.c) ![p,q,x,y] f).trans_eq ?_
  rw [best]
  have base : baseCost B.c v w f = baseCost B.c w v f := by
    unfold baseCost
    apply Finset.sum_congr rfl
    intro e _
    have perm : exterior B.G v w e ↔ exterior B.G w v e := by unfold DoubleStarExterior.exterior; tauto
    simp only [perm]
  simp only [rowCost,onePorts,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,base]
  omega

theorem one_one_right (S : SingleArm D s) {t : Terminal n m} (T : SingleArm E t)
    {i j : Fin 3} (J : Shared D E (SingleArm.port i) (SingleArm.port j))
    (flip rev : Bool) (U : Row n m) (seed : T.price U = -2) :
    price B.c v w (onePorts D i flip E j rev) (baseline B.G B.c)
      ![U j,U j,U (first j rev),U (second j rev)] ≤ -2 - (siteDist (U j) (natural s) : ℤ) :=
  (swap_prices ..).trans (one_one_left T S J.symm rev flip U seed)

/-- The split pairing the two arms at the right endpoint gives a third
root of their color and the all-equal exterior row with the doubled loss six. -/
theorem one_two_right_all (S : SingleArm D s) (hn : 0<n) (hm : 0<m) (x y : Terminal n m)
    (tx : E.neighbor (0,false) = B.G.terminal x) (ty : E.neighbor (0,true)=B.G.terminal y)
    (other : CutParity.Ordinary B.G (E.neighbor (1,true))) {i : Fin 3}
    (J : Shared D E (SingleArm.port i) (1,false)) :
    dist x y=2 ∧ ∃ a : Terminal n m, dist a x=2 ∧ dist a y=2 ∧ ∀ flip,
      price B.c v w (twoPorts D i flip E) (baseline B.G B.c)
        ![natural a,natural a,natural a] ≤ -6-(siteDist (natural s) (natural a) : ℤ) := by
  have ord : ∀ b : Bool, CutParity.Ordinary B.G (E.neighbor (1,b)) := by
    intro b
    cases b with
    | false => rw [J.back]; exact D.ordinary
    | true => exact other
  obtain ⟨a,f,_,labels,ax,ay,eq⟩ := B.double_arm_pin E (pinned_minmax _ hn hm) x y tx ty ord
  refine ⟨B.terminal_arm_pair E tx ty,a,ax,ay,?_⟩
  intro flip
  have fv : f.val v=natural a := J.back ▸ labels false
  have ex := exterior_eq J.symm f
  have swap : outside E D f=outside D E f := by simp only [outside,or_comm]
  rw [other_sum (fun k => (siteDist (f.val v) (f.val (D.neighbor k)) : ℝ)) i flip,swap,fv,S.root,f.property] at ex
  have bound := lower_than_assignment (twoPorts D i flip E) ![natural a,natural a,natural a] D E f
  simp only [Fin.sum_univ_three,twoPorts,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,labels,dist_self,Nat.cast_zero,add_zero] at bound
  rw [siteDist_symm (f.val (D.neighbor (SingleArm.port (first i flip)))) (natural a),
      siteDist_symm (f.val (D.neighbor (SingleArm.port (second i flip)))) (natural a)] at bound
  rw [siteDist_symm (natural s) (natural a)]
  apply from_real
  push_cast
  linarith only [bound,ex,eq]

theorem one_two_right (S : SingleArm D s) (hn : 0<n) (hm : 0<m) (x y : Terminal n m)
    (tx : E.neighbor (0,false) = B.G.terminal x) (ty : E.neighbor (0,true)=B.G.terminal y)
    (other : CutParity.Ordinary B.G (E.neighbor (1,true))) {i : Fin 3}
    (J : Shared D E (SingleArm.port i) (1,false)) (flip : Bool) :
    dist x y=2 ∧ ∃ a : Terminal n m, dist a x=2 ∧ dist a y=2 ∧
      price B.c v w (twoPorts D i flip E) (baseline B.G B.c)
        ![natural a,natural a,natural a] ≤ -6-(siteDist (natural s) (natural a) : ℤ) := by
  obtain ⟨xy,a,ax,ay,all⟩ := one_two_right_all S hn hm x y tx ty other J
  exact ⟨xy,a,ax,ay,all flip⟩

end
end Multiflow.DoubleClique.DoubleStarWitness
