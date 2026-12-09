import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueLaneOrdinalIndex
import Multiflow.Complexity.Recursion.DoubleCliqueShortcutVisits
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseGeneratorDimension

/-! Construct all full-lane shortcuts of a cone generator from shared input
cells and cached site-local ranks. Chain traversal, including discarded
loops, performs a single charged successor lookup per visited lane copy. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly AlgorithmArithmeticSparse FullLanePairing
open private slot from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels
open private first forward fuel seeds fromVertex toVertex chain_walk ends siteIndex pinned startsAt
  from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorShortcuts
open private measured measured_spec from Multiflow.Complexity.Recursion.DoubleCliqueShortcutVisits
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G)

private def cachedIndex (site : Bundle G → Site G) (w : Bundle G → ℕ) (ok : w=fullWidth G D ps) :
    Work (Index (fullWidth G D ps) site) :=
  let a := FullLanePairing.index w site
  ⟨ok ▸ a.value,a.ops⟩

private def siteTotal {site : Bundle G → Site G} (a : Index (fullWidth G D ps) site) (x : Site G) : ℕ :=
  ∑ b : Bundle G, if a.sites[b.val]=x then a.units[b.val] else 0

private theorem siteTotal_eq {site : Bundle G → Site G} (a : Index (fullWidth G D ps) site) (x : Site G) :
    siteTotal G D ps a x = total (fullWidth G D ps) site x := by
  simp only [siteTotal,total,a.sites_eq,a.units_eq]

/-- Every argument that varies across seeds is either a table lookup or a
single scan of the indexed bundles. -/
private def one (step : Copy G D ps → Option (Copy G D ps)) (stepEq : step=forward G D ps)
    (budget : ℕ) (budgetEq : budget=fuel G D ps) (s : Seed G D ps) (a : Copy G D ps)
    (firstEq : a=first G D ps s) : Shortcut G D ps × ℕ := by
  let out := FullLaneChains.collect step budget a
  have spec := FullLaneChains.collect_spec step budget a
  refine (⟨s,fromVertex G D ps a,toVertex G D ps out.2.1,out.1,?_⟩,out.2.2)
  rw [spec.1,spec.2.1,stepEq,budgetEq,firstEq]
  exact chain_walk G D ps _ _ (ends G D ps s)

private theorem one_eq (step : Copy G D ps → Option (Copy G D ps)) (stepEq : step=forward G D ps)
    (budget : ℕ) (budgetEq : budget=fuel G D ps) (s : Seed G D ps) (a : Copy G D ps)
    (firstEq : a=first G D ps s) :
    one G D ps step stepEq budget budgetEq s a firstEq=measured G D ps s := by
  subst step; subst budget; subst a; rfl

structure Traces where
  kept : List (Shortcut G D ps)
  visits : ℕ
  seedCount : ℕ
  kept_eq : kept=shortcuts G D ps
  visits_eq : visits=(measuredShortcuts G D ps).2
  seedCount_eq : seedCount=(seeds G D ps).length

/-- Accept the already materialized numerator table; seed order and output
physical walks agree with the original dependent ordinals at every site. -/
def traceTable (num : Axis G → ℕ) (numEq : num=numerator G (ReserveCore.tails D ps)) :
    Work (Traces G D ps) := by
  let M := LaneClass.count n m*(G.nE*2)
  let J := G.nV*LaneClass.count n m
  let widths := Vector.ofFn fun i : Bundle G => num ((slot G).symm i)/D
  let width (i : Bundle G) := widths[i.val]
  have widthEq : width=fullWidth G D ps := by funext i;simp [width,widths,numEq,fullWidth]
  let into := cachedIndex G D ps (incoming G) width widthEq
  let away := cachedIndex G D ps (outgoing G) width widthEq
  let pinTable := Vector.ofFn (OptimizedPricing.SparseNewton.fixed G)
  let pin (x : Site G) := pinTable[x.1.val]
  have pinEq : pin=pinned G := by funext x;simp [pin,pinTable,pinned]
  let offsets := Vector.ofFn fun v : Fin J =>
    let x := (siteIndex G).symm v
    if pin x then 0 else siteTotal G D ps into.value x
  have offsetsEq (v : Fin J) :
      offsets[v.val]=(if pinned G ((siteIndex G).symm v) then 0 else
        total (fullWidth G D ps) (incoming G) ((siteIndex G).symm v)) := by
    simp only [offsets,Vector.getElem_ofFn,pinEq,siteTotal_eq]
  let excess := Vector.ofFn fun v : Fin J =>
    siteTotal G D ps away.value ((siteIndex G).symm v) - offsets[v.val]
  let count (v : Fin J) := startsAt G D ps ((siteIndex G).symm v)
  have countEq : (fun v : Fin J => excess[v.val])=count := by
    funext v
    simp only [excess,Vector.getElem_ofFn,siteTotal_eq,offsetsEq,count,startsAt,starts]
  let all := FullLanePairing.enumerate count (fun v : Fin J => excess[v.val]) countEq
  have allEq : all.value=seeds G D ps := enumerate_eq .. 
  let budget := ∑ b, width b
  have budgetEq : budget=fuel G D ps := by simp [budget,widthEq,fuel]
  let step := FullLanePairing.successor into.value away.value pin
  have stepEq : step=forward G D ps := by simp only [step,successor_eq,pinEq,forward]
  let run (s : Seed G D ps) := by
    let v := s.1
    let x := (siteIndex G).symm v
    let p := offsets[v.val]+s.2.val
    have fits : p<total (fullWidth G D ps) (outgoing G) x := by
      have h := s.2.isLt
      change s.2.val < total (fullWidth G D ps) (outgoing G) x - _ at h
      dsimp only [p]
      rw [offsetsEq]
      dsimp only [v,x] at h ⊢
      omega
    let a := away.value.select x ⟨p,fits⟩
    have eq : a=first G D ps s := by
      simp only [a,Index.select_eq,first,startAt,p,offsetsEq,v,x]
    exact one G D ps step stepEq budget budgetEq s a eq
  have runEq (s : Seed G D ps) : run s=measured G D ps s := one_eq .. 
  let result := all.value.map run
  let kept := (result.map Prod.fst).filter fun z => decide (z.src≠z.dst)
  let visits := (result.map Prod.snd).sum
  have exactRun : (kept,visits)=measuredShortcuts G D ps := by
    simp only [kept,visits,result,allEq,funext runEq,measuredShortcuts]
  let data : Traces G D ps := ⟨kept,visits,all.value.length,
    (congrArg Prod.fst exactRun).trans (measuredShortcuts_eq G D ps),congrArg Prod.snd exactRun,congrArg List.length allEq⟩
  exact ⟨data,16*(M+1)^2+8*(J+1)^2+16*(J+1)*(M+1)+8*(G.nV+1)*(n+m+1)+
    16*(J+M+2)*(data.seedCount+1)+16*(M+1)*(data.visits+1)⟩

theorem seeds_size (pos : 0<D) :
    (seeds G D ps).length≤2*LaneClass.count n m*G.nE+ps.length := by
  simp only [seeds,List.length_ofFn,(siteIndex G).symm.sum_comp (startsAt G D ps)]
  change (∑ a, FullLanePairing.starts (fullWidth G D ps) (incoming G) (outgoing G)
    (fun x => OptimizedPricing.SparseNewton.fixed G x.1) a) ≤ _
  simp only [full_starts]
  exact tail_starts G D pos ps _ (by intro v;simp [OptimizedPricing.SparseNewton.fixed])

theorem traceTable_work {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    (num : Axis G → ℕ) (eq : num=numerator G (ReserveCore.tails g.den g.paths)) :
    let C := LaneClass.count n m
    let N := inputSize G
    (traceTable G g.den g.paths num eq).ops ≤ 800*(C+1)^2*N^3 := by
  let C := LaneClass.count n m
  let N := inputSize G
  let B := (C+1)*N
  let z := (traceTable G g.den g.paths num eq).value
  have big : 1≤N := by dsimp [N,inputSize];omega
  have nn : N≤B := Nat.le_mul_of_pos_left _ (by omega)
  have mass := z.visits_eq.le.trans (piece_shortcut_calls G g adm)
  have ps : g.paths.length≤G.nE := by simpa [GeneratorCore.Piece.paths,GeneratorCore.counts] using
    (CapacityRays.stock_count g.rays).trans g.sparse
  have seeds := z.seedCount_eq.le.trans (seeds_size G _ _ (GeneratorCore.commonDen_pos _))
  have v : G.nV+1≤N := by dsimp [N,inputSize];omega
  have e : G.nE+1≤N := by dsimp [N,inputSize];omega
  have Bv := Nat.mul_le_mul_left (C+1) v
  have Be := Nat.mul_le_mul_left (C+1) e
  have roots := OptimizedPricing.SparseNewton.QueryBudget.terminal_count G
  have a : C*(G.nE*2)+1≤2*B := by dsimp [B];nlinarith only [Be]
  have b : G.nV*C+1≤B := by dsimp [B];nlinarith only [Bv]
  have d : z.seedCount+1≤3*B := by change _≤2*C*G.nE+_ at seeds;dsimp [B];nlinarith only [seeds,ps,Be]
  have f : z.visits+1≤2*N^2 := by
    have t := Nat.mul_le_mul (by omega : G.nE≤N) e
    nlinarith only [mass,t,Nat.one_le_pow 2 N big]
  change 16*(C*(G.nE*2)+1)^2+8*(G.nV*C+1)^2+16*(G.nV*C+1)*(C*(G.nE*2)+1)+
    8*(G.nV+1)*(n+m+1)+16*(G.nV*C+C*(G.nE*2)+2)*(z.seedCount+1)+
    16*(C*(G.nE*2)+1)*(z.visits+1)≤_
  have h₁ := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left a 2)
  have h₂ := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left b 2)
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul_left 16 b) a
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (v.trans nn)) (by omega : n+m+1≤B)
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega : G.nV*C+C*(G.nE*2)+2≤3*B)) d
  have h₆ := Nat.mul_le_mul (Nat.mul_le_mul_left 16 a) f
  have G1 : B^2≤(C+1)^2*N^3 := by
    dsimp [B];rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right big (by decide))
  have G2 : B*N^2≤(C+1)^2*N^3 := by
    have nc : C+1≤(C+1)^2 := Nat.le_self_pow (by decide) _
    dsimp [B]
    nlinarith only [Nat.mul_le_mul_right (N^3) nc]
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,G1,G2,Nat.zero_le ((C+1)^2*N^3)]

end Multiflow.DoubleClique.GeneratorChannels
