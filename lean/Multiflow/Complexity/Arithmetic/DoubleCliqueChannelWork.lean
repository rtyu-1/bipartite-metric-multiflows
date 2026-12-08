import Multiflow.Complexity.Recursion.DoubleCliqueShortcutWork

/-! The directed physical numerator table splits into full-copy work and
signed remainders on the original edges. The full part is evaluated on the
actual shortcut list, while all interior contributions telescope on the
original route stock. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly StockLanes SparseTurns SparseTurns.SwitchGraph
open private slot from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels
open private owner_port from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
open private boundary from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueStockLanes
variable {n m : ℕ} (G : Network n m)

def remainderNet (D : ℕ) (ps : Counts G) (e : Fin G.nE) (c : Class n m) : ℤ :=
  ((numerator G (ReserveCore.tails D ps) (e,c,false) % D : ℕ) : ℤ) -
    ((numerator G (ReserveCore.tails D ps) (e,c,true) % D : ℕ) : ℤ)

def endpointWork (xs : Counts G) (c : Class n m) (q : Fin G.nV → ℝ) : ℝ :=
  (xs.map fun a => if LaneClass.choose a.1.src a.1.dst=c then
    (q (G.terminal a.1.dst)-q (G.terminal a.1.src))*a.2 else 0).sum

def classDelta (c : Class n m) (q : Fin G.nV → ℝ) (i : Axis G) : ℝ :=
  if i.2.1=c then q (LaneCount.target G i).1 - q (LaneCount.source G i).1 else 0

private theorem raw_work (xs : Counts G) (c : Class n m) (q : Fin G.nV → ℝ) :
    (∑ i, classDelta G c q i*(numerator G xs i : ℝ)) = endpointWork G xs c q := by
  let κ := fun j : Key G => if j.1=c then q j.2 else 0
  rw [numerator_work]
  calc
    _ = boundary G (lanes G xs) κ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      obtain ⟨finish,start⟩ := StockLanes.sites G xs r hr
      have same := StockLanes.classes G xs r hr
      have from_ : (LaneCount.source G (key G r)).1=r.source.2 := by
        simpa [LaneCount.source,key,PhysicalLane.record,owner_port] using start
      have to_ : (LaneCount.target G (key G r)).1=r.target.2 := by
        cases rev : r.reverse <;> simpa [LaneCount.target,key,PhysicalLane.record,owner_port,rev] using finish
      simp only [classDelta,from_,to_,κ,same]
      by_cases eq : r.source.1=c <;> simp [key,eq]
    _ = _ := by
      rw [boundary_lanes]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      by_cases eq : LaneClass.choose a.1.src a.1.dst=c <;> simp [κ,eq]

private theorem remainder_work (D : ℕ) (ps : Counts G) (c : Class n m) (q : Fin G.nV → ℝ) :
    (∑ i, classDelta G c q i*((numerator G (ReserveCore.tails D ps) i % D : ℕ) : ℝ)) =
      ∑ e, LineFlow.gradient G q e * (remainderNet G D ps e c : ℝ) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type]
  let num := fun (b : Bool) => ((numerator G (ReserveCore.tails D ps) (e,c,b) % D : ℕ):ℝ)
  let Δ := LineFlow.gradient G q e
  have byClass (j : Class n m) :
      (∑ b : Bool, classDelta G c q (e,j,b) *
        ((numerator G (ReserveCore.tails D ps) (e,j,b) % D : ℕ):ℝ)) =
      if j=c then Δ*(num false-num true) else 0 := by
    by_cases same : j=c
    · subst j
      simp [classDelta,Δ,num,LineFlow.gradient,LaneCount.target,LaneCount.source,Fintype.sum_bool]
      ring
    · simp [classDelta,same]
  simp only [byClass,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Δ,num,remainderNet,Int.cast_sub,Int.cast_natCast]

/-- At every class and potential, the residual slots and the retained
shortcuts reproduce the entire endpoint work of the generator tails. -/
theorem channel_work (D : ℕ) (ps : Counts G) (c : Class n m) (q : Fin G.nV → ℝ) :
    (∑ e, LineFlow.gradient G q e * (remainderNet G D ps e c : ℝ)) +
      D * ((shortcuts G D ps).map (fun r => if shortcutClass G D ps r=c then q r.dst-q r.src else 0)).sum =
    endpointWork G (ReserveCore.tails D ps) c q := by
  let ns := numerator G (ReserveCore.tails D ps)
  let Δ := classDelta G c q
  have parts (i : Axis G) : (ns i : ℝ) = (ns i % D : ℕ) + (D : ℝ)*(ns i / D : ℕ) := by
    exact_mod_cast (Nat.mod_add_div (ns i) D).symm
  have split (i : Axis G) : Δ i * (ns i : ℝ) =
      Δ i*((ns i % D : ℕ):ℝ) + D*(Δ i*((ns i / D : ℕ):ℝ)) := by rw [parts]; ring
  have full : (∑ i : Axis G, Δ i * ((ns i / D : ℕ):ℝ)) =
      ((shortcuts G D ps).map (fun r => if shortcutClass G D ps r=c then q r.dst-q r.src else 0)).sum := by
    rw [←(slot G).symm.sum_comp (fun i => Δ i * ((ns i / D : ℕ):ℝ))]
    simpa only [Δ,classDelta,ns,fullWidth,incoming,outgoing,LaneCount.source,ite_mul,zero_mul]
      using shortcut_work_class G D ps c q
  rw [←raw_work]
  change _ = ∑ i, Δ i*(ns i : ℝ)
  simp only [split,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [full]
  exact congrArg (· + _) (remainder_work G D ps c q).symm

end Multiflow.DoubleClique.GeneratorChannels
