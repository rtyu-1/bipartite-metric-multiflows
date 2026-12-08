import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerWalkRead
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! Deterministic accounting for physical packets at one opened sleeve.
Each active side contributes exactly k grid units; the lists are zipped
in their submitted order. Unaffected rows retain their order. -/
namespace Multiflow.DoubleClique.CornerCopyRead
open CornerPackets GeneratorAssembly Sewing RawPaths
open private append_bill hit_sum partition_sum from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} {G H : Network n m}

def copies (ps : Counts H) : List (Route H) := ps.flatMap fun z => List.replicate z.2 z.1

private theorem copy_spec (k : ℕ) (hk : 0<k) (ps : Counts H) :
    (∀ p ∈ copies ps,supported (interpret k ps) p) ∧
    (∀ f,((copies ps).filter (fun p => p.uses f)).length=loadUnits ps f) ∧
    ((copies ps).map score).sum=rewardUnits ps := by
  induction ps with
  | nil => simp [copies,loadUnits,rewardUnits]
  | cons z zs ih =>
    simp only [copies,List.flatMap_cons]
    constructor
    · intro p hp
      rcases List.mem_append.mp hp with inRow|later
      · obtain ⟨nz,rfl⟩ := List.mem_replicate.mp inRow
        exact ⟨(z.2:ℝ)/k,List.mem_cons_self,div_pos (by exact_mod_cast Nat.pos_of_ne_zero nz)
          (by exact_mod_cast hk)⟩
      · obtain ⟨w,mem,pos⟩ := ih.1 p later
        exact ⟨w,List.mem_cons_of_mem _ mem,pos⟩
    constructor
    · intro e
      change ((List.replicate z.2 z.1++copies zs).filter _).length =
        (if z.1.uses e then z.2 else 0)+loadUnits zs e
      cases h : z.1.uses e <;> simp [List.filter_append,h,ih.2.1]
    · change ((List.replicate z.2 z.1++copies zs).map score).sum =
        dist z.1.src z.1.dst*z.2+rewardUnits zs
      simp [ih.2.2,score,Nat.mul_comm]

private def singles (old : Fin G.nE → Fin H.nE) : (L : List (Route H)) →
    (∀ p ∈ L,{R : List (Route G) // (∀ f,bill R f≤hit p (old f)) ∧ score p≤(R.map score).sum}) →
    {R : List (Route G) // (∀ f,bill R f≤(L.map fun p => hit p (old f)).sum) ∧
      (L.map score).sum≤(R.map score).sum}
  | [],_ => ⟨[],fun _ => le_rfl,le_rfl⟩
  | p::ps,reader =>
    let a := reader p List.mem_cons_self
    let b := singles old ps (fun q mem => reader q (.tail _ mem))
    ⟨a.val++b.val,(fun f => by rw [append_bill]; exact Nat.add_le_add (a.property.1 f) (b.property.1 f)),
      (by simpa using Nat.add_le_add a.property.2 b.property.2)⟩

private abbrev PairPacket (old : Fin G.nE → Fin H.nE) (e : Fin G.nE) (p q : Route H) :=
  {S : List (Route G) // (∀ f,bill S f≤hit p (old f)+hit q (old f)+(if f=e then 1 else 0)) ∧
    score p+score q≤(S.map score).sum+2}

private abbrev PairList (old : Fin G.nE → Fin H.nE) (e : Fin G.nE) (L R : List (Route H)) :=
  {S : List (Route G) // (∀ f,bill S f≤(L.map (hit · (old f))).sum+
    (R.map (hit · (old f))).sum+(if f=e then L.length else 0)) ∧
    (L.map score).sum+(R.map score).sum≤(S.map score).sum+2*L.length}

private def extendPair {old : Fin G.nE → Fin H.nE} {e p q ps qs}
    (a : PairPacket old e p q) (b : PairList old e ps qs) : PairList old e (p::ps) (q::qs) :=
  ⟨a.val++b.val,fun f => by
    rw [append_bill]
    have h := Nat.add_le_add (a.property.1 f) (b.property.1 f)
    by_cases eq : f=e <;> simp [eq] at h ⊢ <;> omega,by
    have h := Nat.add_le_add a.property.2 b.property.2
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.length_cons]
    omega⟩

private def pairs (old : Fin G.nE → Fin H.nE) (e : Fin G.nE) :
    (L R : List (Route H)) → L.length=R.length →
    (∀ p ∈ L,∀ q ∈ R,PairPacket old e p q) → PairList old e L R
  | [],[],_,_ => ⟨[],by simp [bill],by simp⟩
  | [],_::_,same,_ => False.elim (by simp at same)
  | _::_,[],same,_ => False.elim (by simp at same)
  | p::ps,q::qs,same,reader =>
    extendPair (reader p List.mem_cons_self q List.mem_cons_self)
      (pairs old e ps qs (by simpa using same) (fun t h u j => reader t (.tail _ h) u (.tail _ j)))

def reconcile (P : List (Route H)) (old : Fin G.nE → Fin H.nE) (e : Fin G.nE)
    (x y : Fin H.nE) (k : ℕ) (exclusive : ∀ p ∈ P,p.uses x=true → p.uses y=false)
    (leftCount : (P.filter fun p => p.uses x).length=k)
    (rightCount : (P.filter fun p => p.uses y).length=k)
    (plain : ∀ p ∈ P,p.uses x=false → p.uses y=false →
      {S : List (Route G) // (∀ f,bill S f≤hit p (old f)) ∧ score p≤(S.map score).sum})
    (pair : ∀ p ∈ P,p.uses x=true → ∀ q ∈ P,q.uses y=true →
      {S : List (Route G) // (∀ f,bill S f≤hit p (old f)+hit q (old f)+(if f=e then 1 else 0))
        ∧ score p+score q≤(S.map score).sum+2}) :
    {S : List (Route G) // (∀ f,bill S f≤(P.filter fun p => p.uses (old f)).length+
      (if f=e then k else 0)) ∧ (P.map score).sum≤(S.map score).sum+2*k} := by
  let straight := P.filter (fun p => !p.uses x && !p.uses y)
  let left := P.filter (fun p => p.uses x)
  let right := P.filter (fun p => p.uses y)
  obtain ⟨U,bu,gu⟩ := singles old straight (by
    intro p hp
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ht
    exact plain p hm ht.1 ht.2)
  obtain ⟨V,bv,gv⟩ := pairs old e left right (leftCount.trans rightCount.symm) (by
    intro p hp q hq
    obtain ⟨mp,hp⟩ := List.mem_filter.mp hp
    obtain ⟨mq,hq⟩ := List.mem_filter.mp hq
    exact pair p mp hp q mq hq)
  have part (f : Route H → ℕ) : (P.map f).sum =
      (straight.map f).sum+(left.map f).sum+(right.map f).sum := partition_sum P x y exclusive f
  have len : left.length=k := leftCount
  refine ⟨U++V,fun f => ?_,?_⟩
  · rw [append_bill,←hit_sum,part]
    have a := bu f
    have b := bv f
    rw [len] at b
    omega
  · rw [part,List.map_append,List.sum_append]
    have a := gu
    have b := gv
    rw [len] at b
    omega

end Multiflow.DoubleClique.CornerCopyRead
