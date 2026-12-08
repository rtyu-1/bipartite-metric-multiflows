import Multiflow.Existence.Splitting.DoubleCliqueJointCorners
import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalCornerRecovery
import Multiflow.Results.Fractionality.DoubleCliqueScaling

/-! The average of the four original corner stocks preserves their
physical routes and fixes both turning tables on one and the same stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open CenterSplit Mixed
variable {n m : ℕ} {G : Network n m}

/-- Equal weights retain every route at every simultaneous corner. -/
def cornerAverage (U : Bool → Bool → Stock G) : Stock G :=
  scale (1/4) (U false false ++ U false true ++ U true false ++ U true true)

theorem mem_cornerAverage (U : Bool → Bool → Stock G) (z : Route G × ℝ) :
    z ∈ cornerAverage U ↔ ∃ a b w, (z.1,w) ∈ U a b ∧ z.2 = 1/4*w := by
  constructor
  · rintro h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_append] at hy
    rcases hy with ((h|h)|h)|h
    · exact ⟨false,false,y.2,h,rfl⟩
    · exact ⟨false,true,y.2,h,rfl⟩
    · exact ⟨true,false,y.2,h,rfl⟩
    · exact ⟨true,true,y.2,h,rfl⟩
  · rintro ⟨a,b,w,h,eq⟩
    apply List.mem_map.mpr
    refine ⟨(z.1,w),?_,Prod.ext rfl eq.symm⟩
    cases a <;> cases b <;> simp_all

private theorem avg_load (U : Bool → Bool → Stock G) (e : Fin G.nE) :
    load (cornerAverage U) e = 1/4 * (load (U false false) e + load (U false true) e +
      load (U true false) e + load (U true true) e) := by
  rw [cornerAverage,load_scale]
  simp [load,add_assoc]

private theorem avg_value (U : Bool → Bool → Stock G) :
    value (cornerAverage U) = 1/4 * (value (U false false) + value (U false true) +
      value (U true false) + value (U true true)) := by
  rw [cornerAverage,value_scale]
  simp [value,add_assoc]

theorem average_bill (U : Bool → Bool → Stock G) (q : Route G → ℝ) :
    bill (cornerAverage U) q = 1/4 * (bill (U false false) q + bill (U false true) q +
      bill (U true false) q + bill (U true true) q) := by
  have sc (F : Stock G) : bill (scale (1/4) F) q = 1/4 * bill F q := by
    simp [bill,scale,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]
  rw [cornerAverage,sc]
  simp [bill,add_assoc]

structure GateMidpoint (F : Stock G) (P : Ports G) : Prop where
  routing : ∀ z ∈ F, 0 < z.2 → crossed (mark P z.1)
  mainLeft : mass F P 0 1 = 1/4
  mainRight : mass F P 0 3 = 1/4
  armLeft : mass F P 2 1 = 1/2
  armRight : mass F P 2 3 = 1/2

namespace PairedGates
variable {B : CenterCase n m centerOrigin} {e : Fin B.G.nE} (P : PairedGates B e)

private theorem corner_table (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4) (b k : Bool) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (cap : load F e ≤ 1/2) (localCap : load F (P.leg b k) ≤ 1/2) :
    let Q := ports (P.fork b)
    (∀ z ∈ F, 0<z.2 → crossed (mark Q z.1)) ∧ mass F Q 0 1 = (if k then 1/2 else 0) ∧
      mass F Q 0 3 = (if k then 0 else 1/2) ∧ mass F Q 2 1 = 1/2 ∧ mass F Q 2 3 = 1/2 := by
  let D := P.fork b
  have main : D.arm (0,false)=e := P.main b
  obtain ⟨s,r,t,h,left,right,op,term,ot,_,unique,_⟩ := original_gate B dual D f slack (0,false)
    (by rwa [main]) (P.ordinaryNeighbors b _ (by decide))
  have hh : (1,false)=h := by
    by_contra ne
    exact unique _ ne _ (P.arm b)
  have own : D.neighbor (1,false)=B.G.terminal t := hh ▸ term
  obtain ⟨hf,geo⟩ := PhysicalCorner.tight_at_half B f slack e four F valid sat cap
  have half : load F ((ports D).edge 0)=1/2 := by change load F (D.arm (0,false))=_; rwa [main]
  cases k
  · exact corner_turns_first B dual D f F valid sat geo s r t left right own op ot half localCap
  · exact corner_turns_second B dual D f F valid sat geo s r t left right own op ot half localCap

/-- Starting from arbitrary original corner solutions, their quarter-weight
union is a feasible geodesic optimum and has the prescribed table at each end. -/
theorem average_corners (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4)
    (U : Bool → Bool → Stock B.G) (valid : ∀ a b, Feasible B.G B.c (U a b))
    (sat : ∀ a b, SaturatedPairing B.G B.c (U a b)) (cap : ∀ a b, load (U a b) e ≤ 1/2)
    (localCap : ∀ a b k, load (U a b) (P.leg k (if k then b else a)) ≤ 1/2) :
    Feasible B.G B.c (cornerAverage U) ∧ SaturatedPairing B.G B.c (cornerAverage U) ∧
      load (cornerAverage U) e = 1/2 ∧
      (∀ z ∈ cornerAverage U, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) ∧
      ∀ k, GateMidpoint (cornerAverage U) (ports (P.fork k)) := by
  have af : Feasible B.G B.c (cornerAverage U) := by
    constructor
    · intro z hz
      obtain ⟨a,b,w,mem,eq⟩ := (mem_cornerAverage U z).mp hz
      exact eq ▸ mul_nonneg (by norm_num) ((valid a b).1 _ mem)
    · intro j; rw [avg_load]
      linarith only [(valid false false).2 j,(valid false true).2 j,(valid true false).2 j,(valid true true).2 j]
  have top (a b) := (ceiling_iff_saturated (valid a b)).mpr (sat a b)
  have sa : SaturatedPairing B.G B.c (cornerAverage U) := by
    apply (ceiling_iff_saturated af).mp
    rw [avg_value,top,top,top,top]
    ring
  have ca : load (cornerAverage U) e ≤ 1/2 := by
    rw [avg_load]
    linarith only [cap false false,cap false true,cap true false,cap true true]
  obtain ⟨hf,geo⟩ := PhysicalCorner.tight_at_half B f slack e four _ af sa ca
  refine ⟨af,sa,hf,geo,?_⟩
  intro k
  let Q := ports (P.fork k)
  have t (a b) := P.corner_table dual f slack four k (if k then b else a) (U a b)
    (valid a b) (sat a b) (cap a b) (localCap a b k)
  have row (i j : Fin 4) : mass (cornerAverage U) Q i j = 1/4 * (mass (U false false) Q i j +
      mass (U false true) Q i j + mass (U true false) Q i j + mass (U true true) Q i j) := average_bill U _
  constructor
  · intro z hz pos
    obtain ⟨a,b,w,mem,eq⟩ := (mem_cornerAverage U z).mp hz
    exact (t a b).1 (z.1,w) mem (by linarith only [pos,eq])
  · rw [row,(t false false).2.1,(t false true).2.1,(t true false).2.1,(t true true).2.1]
    cases k <;> norm_num
  · rw [row,(t false false).2.2.1,(t false true).2.2.1,(t true false).2.2.1,(t true true).2.2.1]
    cases k <;> norm_num
  · rw [row,(t false false).2.2.2.1,(t false true).2.2.2.1,(t true false).2.2.2.1,(t true true).2.2.2.1]
    norm_num
  · rw [row,(t false false).2.2.2.2,(t false true).2.2.2.2,(t true false).2.2.2.2,(t true true).2.2.2.2]
    norm_num

open private equal_on from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm

private theorem other_leg (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4) (b k : Bool) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (cap : load F e ≤ 1/2) (localCap : load F (P.leg b k) ≤ 1/2) (z : Route B.G × ℝ)
    (mem : z ∈ F) (pos : 0 < z.2) (hit : z.1.uses e=true) : z.1.uses (P.leg b (!k))=true := by
  let Q := ports (P.fork b)
  obtain ⟨route,lo,hi,_,_⟩ := P.corner_table dual f slack four b k F valid sat cap localCap
  have main : mark Q z.1 0=true := by change z.1.uses ((P.fork b).arm (0,false))=true; rwa [P.main]
  have eq : mark Q z.1 1 = !mark Q z.1 3 := by
    rcases route z mem pos with empty|cross
    · exact False.elim (Bool.noConfusion (main.symm.trans (empty 0)))
    · exact cross.2
  have absent (i : Fin 4) (no : mass F Q 0 i=0) : mark Q z.1 i=false := by
    let q (p : Route B.G) := double (mark Q p) 0 i
    have nn (p) : 0 ≤ q p := by unfold q double; split <;> norm_num
    have z0 : bill F q ≤ bill F (fun _ => 0) := by rw [show bill F q=0 from no]; simp [bill]
    have noHit := equal_on F valid.1 (fun _ => 0) q (fun t _ _ => nn t.1) z0 z mem pos
    dsimp only [q,double] at noHit
    cases h : mark Q z.1 i
    · rfl
    · norm_num [main,h] at noHit
  cases k
  · have no := absent 1 lo
    change mark Q z.1 3 = true
    cases h : mark Q z.1 3
    · rw [no,h] at eq; contradiction
    · rfl
  · have no := absent 3 hi
    change mark Q z.1 1 = true
    simp [eq,no]

/-- Every pair of candidate legs, one at either gate, lies on a positive
route of this same average stock through the priced physical edge. -/
theorem average_joint_routes (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4)
    (U : Bool → Bool → Stock B.G) (valid : ∀ a b, Feasible B.G B.c (U a b))
    (sat : ∀ a b, SaturatedPairing B.G B.c (U a b)) (cap : ∀ a b, load (U a b) e ≤ 1/2)
    (localCap : ∀ a b k, load (U a b) (P.leg k (if k then b else a)) ≤ 1/2) (a b : Bool) :
    ∃ z ∈ cornerAverage U, 0<z.2 ∧ z.1.uses e=true ∧ z.1.uses (P.leg false a)=true ∧
      z.1.uses (P.leg true b)=true := by
  let H := U (!a) (!b)
  have hf := (PhysicalCorner.tight_at_half B f slack e four H (valid _ _) (sat _ _) (cap _ _)).1
  obtain ⟨p,w,mem,pos,used⟩ := positive_use H e (by rw [hf]; norm_num)
  have left := P.other_leg dual f slack four false (!a) H (valid _ _) (sat _ _) (cap _ _)
    (localCap (!a) (!b) false) (p,w) mem pos used
  have right := P.other_leg dual f slack four true (!b) H (valid _ _) (sat _ _) (cap _ _)
    (localCap (!a) (!b) true) (p,w) mem pos used
  exact ⟨(p,1/4*w),(mem_cornerAverage U _).mpr ⟨!a,!b,w,mem,rfl⟩,mul_pos (by norm_num) pos,
    used,by simpa using left,by simpa using right⟩

/-- The two gates have their quarter/half turn tables on one original
saturated stock. Each choice of an ordinary leg at both ends is realized
by an actual positive path of that stock. -/
theorem midpoint_stock (dual : ∀ H : Network n m, PinnedDuality H) (oe : IsOrdinaryEdge B.G e)
    (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ load F e=1/2 ∧
      (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) ∧
      (∀ k, GateMidpoint F (ports (P.fork k))) ∧
      ∀ a b, ∃ z ∈ F, 0<z.2 ∧ z.1.uses e=true ∧ z.1.uses (P.leg false a)=true ∧
        z.1.uses (P.leg true b)=true := by
  choose U valid sat cap legs using fun (a b : Bool) =>
    P.joint_half_stock dual oe f slack four (fun k => if k then b else a)
  obtain ⟨af,sa,half,geo,tables⟩ := P.average_corners dual f slack four U valid sat cap legs
  exact ⟨_,af,sa,half,geo,tables,P.average_joint_routes dual f slack four U valid sat cap legs⟩

end PairedGates
end
end Multiflow.DoubleClique.Island.PriceFour
