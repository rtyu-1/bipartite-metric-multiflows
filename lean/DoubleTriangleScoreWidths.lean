import FixedTriangleDecision
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! Arithmetic of the measured score scan on the compact rounded rows. The
observed program records the operands and results at each recursive call. -/
namespace Multiflow.DoubleClique.TriangleScoreWidths
open GeneratorAssembly InputPolynomial
open Multiflow.AlgorithmArithmeticSparse (Work)
open private Multiflow.DoubleClique.FixedTriangleDecision.score
  Multiflow.DoubleClique.FixedTriangleDecision.score_spec from FixedTriangleDecision
variable {n m : ℕ} {H : Network n m}

def observed : Counts H → Work ℕ × List ℕ
  | [] => (⟨0,0⟩,[0])
  | (path,w)::rest =>
    let tail := observed rest
    let d := dist path.src path.dst
    let term := d*w
    let total := term+tail.1.value
    let ops := tail.1.ops+6
    (⟨total,ops⟩, d :: w :: term :: tail.1.value :: total :: tail.1.ops :: 6 :: ops :: tail.2)

theorem erase (rows : Counts H) : (observed rows).1 = Multiflow.DoubleClique.FixedTriangleDecision.score rows := by
  induction rows with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨p,w⟩
    simp only [observed,Multiflow.DoubleClique.FixedTriangleDecision.score]
    rw [ih]

private theorem bits_le (x : ℕ) : x.size≤x := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem capacity_total (c : Fin H.nE→ℕ) :
    PathBitSize.capacityBits c ≤ (input H c)^2 := by
  let S := input H c
  have each (e : Fin H.nE) : 1+(c e).size≤S := by
    have bound := Nat.size_le_size (Finset.le_sup (Finset.mem_univ e) : c e≤Finset.univ.sup c)
    dsimp only [S,input]; omega
  calc
    PathBitSize.capacityBits c ≤ ∑ _ : Fin H.nE, S := Finset.sum_le_sum (fun e _ => each e)
    _ = H.nE*S := by simp
    _ ≤ S^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by dsimp [S,input]; omega)

private theorem dist_le_two (s t : Terminal n m) : dist s t≤2 := by
  cases s <;> cases t <;> simp only [dist] <;> (try split_ifs) <;> decide

/-- The scan records path multiplicities, both operands of each operation,
the product by the terminal distance, every partial score and its counter. -/
theorem scan {c : Fin H.nE→ℕ} {k : ℕ} (hk : 0<k) (grid : k≤4)
    (rows : Counts H) (feasible : Feasible H c (interpret k rows))
    (short : rows.length≤5*H.nE^2) :
    ∀ z∈(observed rows).2, z.size≤40*(input H c)^2 := by
  let S := input H c
  have pos : 1≤S^2 := Nat.one_le_pow _ _ (by dsimp [S,input]; omega)
  have sz : H.nE≤S := by dsimp [S,input];omega
  have rowBits (r : Route H × ℕ) (mem : r∈rows) : r.2.size≤S+2 := by
    obtain ⟨e,_,b,_,_⟩ := PathBitSize.row_bits hk grid feasible mem
    have := Nat.size_le_size (Finset.le_sup (Finset.mem_univ e) : c e≤Finset.univ.sup c)
    dsimp only [S,input];omega
  have visit (part : Counts H) (sub : part.Sublist rows) :
      ∀ z∈(observed part).2, z.size≤40*S^2 := by
    induction part with
    | nil => simp [observed]
    | cons a tail ih =>
      obtain ⟨p,w⟩ := a
      let d := dist p.src p.dst
      let run := observed tail
      have tailSub : tail.Sublist rows := (List.sublist_cons_self (p,w) tail).trans sub
      have total := (PathBitSize.partial_reward_bits hk grid feasible sub).1
      change (d*w + RawPaths.rewardUnits tail).size ≤ _ at total
      have rep := (Multiflow.DoubleClique.FixedTriangleDecision.score_spec tail)
      have val : run.1.value=RawPaths.rewardUnits tail :=
        (congrArg Work.value (erase tail)).trans rep.1
      have ctr : run.1.ops=6*tail.length := (congrArg Work.ops (erase tail)).trans rep.2
      have sumBound : (d*w+run.1.value).size ≤ S^2+3 := by
        rw [val]
        exact total.trans (Nat.add_le_add_right (capacity_total c) _)
      have prodBound := (Nat.size_le_size (Nat.le_add_right (d*w) run.1.value)).trans sumBound
      have tailBound := (Nat.size_le_size (Nat.le_add_left run.1.value (d*w))).trans sumBound
      have s2 : S≤S^2 := Nat.le_self_pow (by decide : 2≠0) S
      have width := rowBits (p,w) (sub.subset (by simp))
      change w.size≤S+2 at width
      have distance := (bits_le d).trans (dist_le_two p.src p.dst)
      have count := (Nat.mul_le_mul_left 6 (sub.length_le.trans short))
      have ss := Nat.pow_le_pow_left sz 2
      change 6*(tail.length+1)≤6*(5*H.nE^2) at count
      have opBound : run.1.ops+6≤30*S^2 := by rw [ctr]; omega
      have literal := bits_le 6
      have op0 := bits_le run.1.ops
      have op1 := bits_le (run.1.ops+6)
      intro z mem
      change z∈d :: w :: d*w :: run.1.value :: (d*w+run.1.value) :: run.1.ops :: 6 :: (run.1.ops+6) :: run.2 at mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rest
      all_goals first | exact ih tailSub _ rest | omega
  exact visit rows (.refl _)

/-- The six indexed demands, and every intermediate addition in their sum. -/
def demandScan (G : Instance) : List Commodity → ℕ × List ℕ
  | [] => (0,[0])
  | j::js =>
    let tail := demandScan G js
    let total := G.demand j+tail.1
    (total,G.demand j :: tail.1 :: total :: tail.2)

theorem demandScan_value (G : Instance) (js : List Commodity) :
    (demandScan G js).1 = (js.map G.demand).sum := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [demandScan,List.map_cons,List.sum_cons,ih]

theorem quota (G : Instance) {k : ℕ} (grid : k≤4) :
    let scan := demandScan G Commodity.all
    let M := Commodity.all.toFinset.sup G.demand
    (∀ z∈scan.2, z.size≤M.size+7) ∧ (4*scan.1).size≤M.size+7 ∧
      ((4*scan.1)*k).size≤M.size+7 := by
  let M := Commodity.all.toFinset.sup G.demand
  have sum (js : List Commodity) (h : js.Sublist Commodity.all) :
      (demandScan G js).1 ≤ js.length*M ∧ ∀ z∈(demandScan G js).2, z ≤ js.length*M := by
    induction js with
    | nil => simp [demandScan]
    | cons j js ih =>
      have mem := h.subset (show j∈j::js by simp)
      have d : G.demand j≤M := Finset.le_sup (List.mem_toFinset.mpr mem)
      have ⟨s,tail⟩ := ih ((List.sublist_cons_self j js).trans h)
      simp only [demandScan,List.length_cons,Nat.succ_mul,List.mem_cons]
      constructor
      · omega
      · intro z hit
        rcases hit with rfl|rfl|rfl|later
        all_goals first | have := tail z later; omega | omega
  have ⟨s,all⟩ := sum Commodity.all (.refl _)
  change (demandScan G Commodity.all).1≤6*M at s
  change ∀ z∈(demandScan G Commodity.all).2, z≤6*M at all
  have bound {x : ℕ} (h : x≤96*M) : x.size≤M.size+7 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have val := Nat.lt_size_self M
    omega
  refine ⟨fun z hz => bound (by have := all z hz;omega),bound (by omega),bound ?_⟩
  have := Nat.mul_le_mul_left (4*(demandScan G Commodity.all).1) grid
  omega

theorem doubled_score {c : Fin H.nE→ℕ} {k : ℕ} (hk : 0<k) (grid : k≤4)
    (rows : Counts H) (feasible : Feasible H c (interpret k rows)) :
    (2*(Multiflow.DoubleClique.FixedTriangleDecision.score rows).value).size≤(input H c)^2+4 := by
  rw [(Multiflow.DoubleClique.FixedTriangleDecision.score_spec rows).1]
  have h := (PathBitSize.partial_reward_bits hk grid feasible (List.Sublist.refl rows)).1
  have hb := h.trans (Nat.add_le_add_right (capacity_total c) 3)
  apply Nat.size_le.mpr
  change 2*RawPaths.rewardUnits rows < 2^((input H c)^2+3+1)
  rw [pow_succ]
  have := Nat.size_le.mp hb
  omega

end Multiflow.DoubleClique.TriangleScoreWidths
