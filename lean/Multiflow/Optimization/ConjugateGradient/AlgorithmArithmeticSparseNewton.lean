import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseEnergy
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGCorrect

/-! Apply the executable conjugate-gradient subroutine to the actual
fifteen-pair pricing Hessian without constructing its dense matrix. -/
namespace Multiflow.AlgorithmArithmeticSparse
namespace Newton
open AlgorithmArithmeticCG (coordinates Operator SPD)

def operator (rows : List (WeightedRow d)) : Operator d where
  toFun p i := ∑ j : Fin d,hessian rows i j*p j
  map_add' a b := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def realize (rows : List (WeightedRow d)) : AlgorithmArithmeticCG.Product d := fun p =>
  let a := product rows p
  ⟨a.value,a.ops⟩

theorem realizes (rows : List (WeightedRow d)) (x : Vec d) :
    coordinates ((realize rows x).value)=operator rows (coordinates x) := by
  funext i
  exact product_eq_hessian rows x i

theorem spd (G : Instance) {x : Vec (dimension G)} (h : interior G x) :
    SPD (operator (pricingRows G x)) := by
  let rows := pricingRows G x
  have fromArray (a : Fin (dimension G) → ℚ) : coordinates (Vector.ofFn a) = a := by
    funext i; simp [coordinates]
  constructor
  · intro a b
    have hab := pairing_symmetric rows (Vector.ofFn b) (Vector.ofFn a)
    change dotProduct (coordinates (Vector.ofFn b)) (coordinates (realize rows (Vector.ofFn a)).value) =
      dotProduct (coordinates (Vector.ofFn a)) (coordinates (realize rows (Vector.ofFn b)).value) at hab
    rw [realizes,realizes,fromArray,fromArray] at hab
    rw [dotProduct_comm]
    exact hab
  · intro a nonzero
    have existsNZ : ∃ i,a i≠0 := by
      by_contra! all
      exact nonzero (funext all)
    obtain ⟨i,hi⟩ := existsNZ
    have pos := positive_direction G h (Vector.ofFn a) ⟨i,by simpa using hi⟩
    change 0<dotProduct (coordinates (Vector.ofFn a)) (coordinates (realize rows (Vector.ofFn a)).value) at pos
    rwa [realizes,fromArray] at pos

/-- Form the slacks once, then solve from zero for a prescribed Newton
right-hand side. This value contains the computed direction and arithmetic cost. -/
def solve (G : Instance) (x rhs : Vec (dimension G)) : Work (Vec (dimension G)) :=
  (prepare x (constraints G)).bind fun rs =>
  let out := AlgorithmArithmeticCG.solve (realize rs) rhs
  ⟨out.value,out.ops⟩

theorem solve_value (G : Instance) (x rhs : Vec (dimension G)) :
    (solve G x rhs).value = (AlgorithmArithmeticCG.solve (realize (pricingRows G x)) rhs).value := by
  simp [solve,Work.bind,(prepare_spec x _).1,pricingRows]

theorem solve_exact (G : Instance) {x : Vec (dimension G)} (h : interior G x) (rhs : Vec (dimension G)) :
    operator (pricingRows G x) (coordinates (solve G x rhs).value) = coordinates rhs := by
  rw [solve_value]
  exact AlgorithmArithmeticCG.solve_exact _ _ (realizes _) (spd G h) rhs

theorem solve_ops (G : Instance) (x rhs : Vec (dimension G)) :
    (solve G x rhs).ops ≤ (45+124*G.nE+60*G.nV) + 2*dimension G +
      dimension G * (90+248*G.nE+120*G.nV+10*dimension G+3) := by
  have cost (v : Vec (dimension G)) : (realize (pricingRows G x) v).ops≤90+248*G.nE+120*G.nV :=
    (pricing_ops G x v).le
  have upper := AlgorithmArithmeticCG.solve_within _ cost rhs
  simp only [solve,Work.bind,(prepare_spec x _).1,prepare_pricing_ops]
  simpa only [pricingRows,Nat.add_assoc] using Nat.add_le_add_left upper (45+124*G.nE+60*G.nV)

theorem quadratic (G : Instance) (x rhs : Vec (dimension G)) :
    (solve G x rhs).ops ≤ 6200*(1+G.nV+G.nE)^2 := by
  apply (solve_ops G x rhs).trans
  unfold dimension
  nlinarith [Nat.zero_le G.nV, Nat.zero_le G.nE, Nat.zero_le (G.nV*G.nE),
    Nat.zero_le (G.nV^2),Nat.zero_le (G.nE^2)]

end Newton
end Multiflow.AlgorithmArithmeticSparse
