import Multiflow.Center.SplitPrices.DoubleCliquePriceFourPrefixes
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners

/-! Both actual endpoint forks of a price-four edge use a common
indexing. The two ordinary side legs at either gate have zero price
for every slack-one pin pricing the central edge at four. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open private ordinary_ends price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open private index_ord from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
variable {n m : ℕ} {B : CenterCase n m centerOrigin}

structure PairedGates (B : CenterCase n m centerOrigin) (e : Fin B.G.nE) where
  fork : ∀ b : Bool, FourFork B.G B.c (gateVertex e b)
  main : ∀ b, (fork b).arm (0,false)=e
  protectedRoot : Bool → Terminal n m
  arm : ∀ b, (fork b).neighbor (1,false)=B.G.terminal (protectedRoot b)
  ordinaryNeighbors : ∀ b i, i≠(1,false) → CutParity.Ordinary B.G ((fork b).neighbor i)

namespace PairedGates
variable {e : Fin B.G.nE} (P : PairedGates B e)

def leg (b k : Bool) := (P.fork b).arm (if k then 1 else 0,true)

theorem away (b k : Bool) : P.leg b k≠e := by
  intro eq
  have same := (P.fork b).arm.injective (eq.trans (P.main b).symm)
  exact Bool.noConfusion (congrArg Prod.snd same)

theorem ordinary (b k : Bool) : IsOrdinaryEdge B.G (P.leg b k) :=
  index_ord _ _ (P.ordinaryNeighbors b _ (by cases k <;> decide))

theorem leg_incident (b k : Bool) : (B.G.edge (P.leg b k)).1=gateVertex e b ∨ (B.G.edge (P.leg b k)).2=gateVertex e b :=
  incident ((P.fork b).joined (if k then 1 else 0,true))

/-- The four side legs occupy four distinct physical edge records. -/
theorem leg_injective (dual : ∀ H : Network n m, PinnedDuality H) :
    Function.Injective (fun q : Bool × Bool => P.leg q.1 q.2) := by
  let x := (B.G.edge e).1
  let y := (B.G.edge e).2
  have oe : CutParity.Ordinary B.G x := (P.fork false).ordinary
  have loops := B.loopScan (by decide) dual (P.protectedRoot false) x oe
  have noPar := B.parallelScan (by decide) dual x oe loops
  have edge : B.G.Joins e x y := Or.inl (Prod.eta _).symm
  have nl := B.loopScan (by decide) dual (P.protectedRoot false) x oe e
    (by rw [B.one]; decide)
  have diff : x≠y := fun eq => nl ((Prod.eta _).symm.trans (congrArg (fun z => (x,z)) eq.symm))
  have between (i j) : P.leg false i ≠ P.leg true j := by
    intro same
    have l := P.leg_incident false i
    have r := P.leg_incident true j
    rw [← same] at r
    let k := P.leg false i
    change (B.G.edge k).1=x ∨ (B.G.edge k).2=x at l
    change (B.G.edge k).1=y ∨ (B.G.edge k).2=y at r
    have cross : B.G.Joins k x y := by
      rcases l with l|l <;> rcases r with r|r
      · exact (diff (l.symm.trans r)).elim
      · exact Or.inl (Prod.ext l r)
      · exact Or.inr (Prod.ext r l)
      · exact (diff (l.symm.trans r)).elim
    exact noPar ⟨e,k,y,(P.away false i).symm,by rw [B.one]; decide,by rw [B.one]; decide,edge,cross⟩
  have local_eq (b i j : Bool) (eq : P.leg b i=P.leg b j) : i=j := by
    have hk := congrArg Prod.fst ((P.fork b).arm.injective eq)
    cases i <;> cases j <;> simp_all [leg]
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  change P.leg a i=P.leg b j at eq
  cases a <;> cases b
  · exact congrArg (fun k => (false,k)) (local_eq _ _ _ eq)
  · exact (between _ _ eq).elim
  · exact (between _ _ eq.symm).elim
  · exact congrArg (fun k => (true,k)) (local_eq _ _ _ eq)

theorem zero (dual : ∀ H : Network n m, PinnedDuality H) (g : Pinned B.G)
    (slack : pinnedCost B.c g=terminalCeiling B.G B.c+1) (four : price g e=4)
    (b k : Bool) : price g (P.leg b k)=0 :=
  original_side_zero B dual (P.fork b) g slack (0,false) (if k then 1 else 0,true)
    (by cases k <;> decide) (by rwa [P.main]) (P.ordinaryNeighbors b _ (by decide))
    (P.ordinaryNeighbors b _ (by cases k <;> decide))

private theorem co_use (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (half : load F e=1/2) (loose : ∀b k, load F (P.leg b k)<1)
    (fg : ∀z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst) (b k : Bool) :
    ∃z∈F, 0<z.2 ∧ z.1.uses e=true ∧ z.1.uses (P.leg b k)=true := by
  let D := P.fork b
  have hit : price f (D.arm (0,false))=4 := by rwa [show D.arm (0,false)=e from P.main b]
  obtain ⟨s,t,a,h,xs,_,_,own,apart,_,ordinary,_⟩ := original_gate B dual D f slack (0,false) hit (P.ordinaryNeighbors b _ (by decide))
  have atRoot : (1,false)=h := by by_contra ne; exact ordinary _ ne _ (P.arm b)
  have tag : a=P.protectedRoot b := B.G.terminal_injective (own.symm.trans (atRoot ▸ P.arm b))
  have fee : 0<price f (D.arm (1,false)) := by
    rw [price_arm,xs,show D.neighbor (1,false)=B.G.terminal (P.protectedRoot b) from P.arm b,f.property,←tag,natural_distance,apart]
    decide
  have rem (i : FourPorts) (i0 : i≠(0,false)) (i2 : i≠(1,false)) : load F (D.arm i)<1 := by
    obtain ⟨a,r⟩ := i
    fin_cases a <;> cases r
    · exact (i0 rfl).elim
    · exact loose b false
    · exact (i2 rfl).elim
    · exact loose b true
  obtain ⟨z,mem,pos,main,other,_⟩ := both_half_partners B dual D f F feas sat fg
    (0,false) (1,false) (by decide) hit fee (by rwa [show D.arm (0,false)=e from P.main b]) rem
    (if k then 1 else 0,true) (by cases k <;> decide) (by cases k <;> decide)
  exact ⟨z,mem,pos,(P.main b) ▸ main,other⟩

theorem prefix_budget (dual : ∀ H : Network n m, PinnedDuality H) (f g : Pinned B.G) (F : Stock B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (half : load F e=1/2)
    (loose : ∀b k, load F (P.leg b k)<1)
    (fg : ∀z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (gg : ∀z∈F, 0<z.2 → pathLength (lengthOf g.val) z.1=dist z.1.src z.1.dst) :
    ∃ α β : ℕ, α+price g e+β=4 ∧ (∀k,price g (P.leg false k)≤α) ∧ (∀k,price g (P.leg true k)≤β) := by
  obtain ⟨s,t,fs,ft,far⟩ := natural_pair four
  have edge : B.G.Joins e (B.G.edge e).1 (B.G.edge e).2 := Or.inl (Prod.eta _).symm
  obtain ⟨sum,legs⟩ := stock_prefix_prices f g F e _ _ edge s t far fs ft (by rw [half]; norm_num) fg gg
  have all b k := legs (P.leg b k) (P.away b k) (P.co_use dual f slack four F feas sat half loose fg b k)
  exact ⟨_,_,sum,fun k => (all false k).1 (P.leg_incident false k),fun k => (all true k).2 (P.leg_incident true k)⟩

end PairedGates

private theorem one_selected (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (e j : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j) (ne : j≠e) (four : price f e=4)
    (v : Fin B.G.nV) (ov : CutParity.Ordinary B.G v) (ie : (B.G.edge e).1=v ∨ (B.G.edge e).2=v)
    (ij : (B.G.edge j).1=v ∨ (B.G.edge j).2=v) :
    ∃ (D : FourFork B.G B.c v) (t : Terminal n m), D.arm (0,false)=e ∧ D.arm (0,true)=j ∧
      D.neighbor (1,false)=B.G.terminal t ∧ ∀ i, i≠(1,false) → CutParity.Ordinary B.G (D.neighbor i) := by
  obtain ⟨s,_,_,_,_⟩ := natural_pair four
  have nl := B.loopScan (by decide) dual s v ov
  obtain ⟨D,first,second⟩ := fourFork_starting_at B.normal ov nl e j ne.symm (by rw [B.one]; decide) (by rw [B.one]; decide) ie ij
  have ordE := (ordinary_ends (first ▸ oe) (D.joined (0,false))).2
  have ordJ := (ordinary_ends (second ▸ oj) (D.joined (0,true))).2
  obtain ⟨_,_,t,h,_,_,_,arm,_,h0,rest,_⟩ := original_gate B dual D f slack _ (first ▸ four) ordE
  have h1 : h≠(0,true) := fun eq => ordJ t (eq ▸ arm)
  let σ := Equiv.swap (1,false) h
  have fix₀ : σ (0,false)=(0,false) := Equiv.swap_apply_of_ne_of_ne (by decide) h0.symm
  have fix₁ : σ (0,true)=(0,true) := Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm
  have own : σ (1,false)=h := Equiv.swap_apply_left _ _
  refine ⟨D.permuted σ,t,(congrArg D.arm fix₀).trans first,(congrArg D.arm fix₁).trans second,(congrArg D.neighbor own).trans arm,?_⟩
  intro i hi
  exact rest (σ i) (fun eq => hi (σ.injective (eq.trans own.symm)))

theorem pairedGates_of_selected (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (four : price f e=4)
    (selected : Bool → Fin B.G.nE) (ord : ∀b, IsOrdinaryEdge B.G (selected b)) (away : ∀b, selected b≠e)
    (atGate : ∀b, (B.G.edge (selected b)).1=gateVertex e b ∨ (B.G.edge (selected b)).2=gateVertex e b) :
    ∃ P : PairedGates B e, ∀ b, P.leg b false=selected b := by
  classical
  have ov (b : Bool) : CutParity.Ordinary B.G (gateVertex e b) := by cases b; exact oe.1; exact oe.2
  have atE (b : Bool) : (B.G.edge e).1=gateVertex e b ∨ (B.G.edge e).2=gateVertex e b := by cases b <;> simp [gateVertex]
  choose D t main pick arm rest using fun b => one_selected B dual f slack e (selected b) oe (ord b) (away b) four _ (ov b) (atE b) (atGate b)
  exact ⟨⟨D,main,t,arm,rest⟩,pick⟩

end
end Multiflow.DoubleClique.Island.PriceFour
