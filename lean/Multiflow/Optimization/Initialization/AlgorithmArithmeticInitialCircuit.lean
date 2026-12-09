import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialBox

/-! Direction spaces of the boxed system preserve circuits and all absolute
coordinate ratios. Every extra entry is a signed copy of an original entry,
and every original entry still occurs in the first block. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox
variable {n : Nat}

def copy (d : Vec n) (R : ℚ) (w : Vec n) : Box d R
  | .inl i => w i
  | .inr (.inl i) => -w i
  | .inr (.inr i) => w i.val

def source {d : Vec n} {R : ℚ} : Index d R → Fin n
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr i) => i.val

theorem copy_abs (d w : Vec n) (R : ℚ) (j : Index d R) :
    |copy d R w j| = |w (source j)| := by
  rcases j with i | i
  · rfl
  · rcases i with i | i
    · exact abs_neg _
    · rfl

theorem copy_zero (d w : Vec n) (R : ℚ) (j : Index d R) :
    copy d R w j=0 ↔ w (source j)=0 := by
  rw [←abs_eq_zero,copy_abs,abs_eq_zero]

theorem lift_difference (d w z : Vec n) (R : ℚ) (j : Index d R) :
    lift d w R j - lift d z R j = copy d R (fun i=>w i-z i) j := by
  rcases j with i | i
  · dsimp [lift,copy];ring
  · rcases i with i | i <;> dsimp [lift,copy] <;> ring

def Included {ι : Type} (x y : ι → ℚ) : Prop := ∀ i,y i=0 → x i=0

theorem included_copy (d x y : Vec n) (R : ℚ) :
    Included (copy d R x) (copy d R y) ↔ Included x y := by
  constructor
  · intro h i
    exact h (.inl i)
  · intro h j hy
    exact (copy_zero d x R j).mpr (h _ ((copy_zero d y R j).mp hy))

def Nonzero {ι : Type} (x : ι → ℚ) := ∃ i,x i≠0

theorem nonzero_copy (d w : Vec n) (R : ℚ) : Nonzero (copy d R w) ↔ Nonzero w := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨source j,fun hz=>h ((copy_zero d w R j).mpr hz)⟩
  · rintro ⟨i,h⟩
    exact ⟨.inl i,h⟩

def Circuit {ι : Type} (W : (ι→ℚ) → Prop) (x : ι → ℚ) : Prop :=
  W x ∧ Nonzero x ∧ ∀ y,W y → Nonzero y → Included y x → Included x y

def directions (W : Vec n → Prop) (d : Vec n) (R : ℚ) (v : Box d R) :=
  ∃ w,W w ∧ v=copy d R w

theorem circuit_copy (W : Vec n → Prop) (d w : Vec n) (R : ℚ) :
    Circuit (directions W d R) (copy d R w) ↔ Circuit W w := by
  constructor
  · rintro ⟨⟨x,hx,h⟩,hn,hmin⟩
    have eq : w=x := funext (fun i=>congrFun h (.inl i))
    refine ⟨eq.symm ▸ hx,(nonzero_copy ..).mp hn,?_⟩
    intro z hz nz inc
    exact (included_copy ..).mp (hmin _ ⟨z,hz,rfl⟩ ((nonzero_copy ..).mpr nz) ((included_copy ..).mpr inc))
  · rintro ⟨hw,nz,hm⟩
    refine ⟨⟨w,hw,rfl⟩,(nonzero_copy ..).mpr nz,?_⟩
    rintro _ ⟨z,hz,rfl⟩ hn inc
    exact (included_copy ..).mpr (hm z hz ((nonzero_copy ..).mp hn) ((included_copy ..).mp inc))

def ImbalanceLE {ι : Type} (W : (ι→ℚ) → Prop) (K : ℚ) :=
  ∀ w,Circuit W w → ∀ i j,w j≠0 → |w i| ≤ K*|w j|

theorem imbalance_iff (W : Vec n → Prop) (d : Vec n) (R K : ℚ) :
    ImbalanceLE (directions W d R) K ↔ ImbalanceLE W K := by
  constructor
  · intro h w hw i j hj
    exact h _ ((circuit_copy ..).mpr hw) (.inl i) (.inl j) hj
  · intro h v hv i j hj
    obtain ⟨w,_,eq⟩ := hv.1
    subst v
    rw [copy_abs,copy_abs]
    exact h _ ((circuit_copy ..).mp hv) _ _ (fun zero=>hj ((copy_zero ..).mpr zero))

/-- The homogeneous solution space of the eliminated equations agrees with
the signed-copy description without assuming independence of the row system. -/
theorem directions_iff (W : Vec n → Prop) (d : Vec n) (R : ℚ) (v : Box d R) :
    directions W d R v ↔ W (fun i=>v (.inl i)) ∧
      (∀ i,v (.inr (.inl i))= -v (.inl i)) ∧
      (∀ i,v (.inr (.inr i))=v (.inl i.val)) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨hw,fun _=>rfl,fun _=>rfl⟩
  · rintro ⟨hw,lo,kept⟩
    refine ⟨_,hw,funext fun j=>?_⟩
    rcases j with i|i
    · rfl
    · rcases i with i|i
      · exact lo i
      · exact kept i

end Multiflow.AlgorithmArithmetic.InitialBox
