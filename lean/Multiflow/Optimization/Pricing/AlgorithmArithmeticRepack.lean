import Multiflow.Algorithm.Certificates.AlgorithmFlow
import Multiflow.Model.Duality.GammaDuality

/-! Repack feasible half-unit paths on the original physical edges.
Orient each route, add its doubled weight to directed arcs of its commodity,
and peel whole bottlenecks from the resulting six integral transshipments. -/
namespace Multiflow.AlgorithmArithmetic.Repack
open AlgorithmFlow ThreeTerminal ThreeTerminal.Paths
variable {G : Instance}

private def orient (G : Instance) (step : Fin G.nE × Fin G.nV) : Arc G :=
  (step.1,decide ((G.edge step.1).1=step.2))

private theorem ends {e : Fin G.nE} {u v : Fin G.nV} (h : G.Joins e u v) :
    tail G (orient G (e,v))=u ∧ head G (orient G (e,v))=v := by
  rcases h with h|h
  · by_cases eq : u=v <;> simp [orient,tail,head,h,eq]
  · simp [orient,tail,head,h]

private theorem orientation {s t : Fin G.nV} (ss : List (Fin G.nE × Fin G.nV))
    (h : G.WalksTo s ss t) :
    Walk (tail G) (head G) (fun _=>1) s t (ss.map (orient G)) ∧
    (ss.map (orient G)).map (head G)=ss.map Prod.snd := by
  induction ss generalizing s with
  | nil => change s=t at h;subst t;exact ⟨.nil _,rfl⟩
  | cons z ss ih =>
    obtain ⟨e,v⟩ := z
    obtain ⟨j,w⟩ := h
    obtain ⟨hs,ht⟩ := ends j
    obtain ⟨walk,heads⟩ := ih w
    refine ⟨?_,by simp [ht,heads]⟩
    rw [List.map_cons,←hs]
    exact .cons _ (by decide) (ht.symm ▸ walk)

def routeArcs (p : Route G) : List (Arc G) := p.steps.map (orient G)

theorem routeArcs_physical (p : Route G) :
    (routeArcs p).map Prod.fst=p.steps.map Prod.fst := by
  simp [routeArcs,orient,List.map_map,Function.comp_def]

theorem routeArcs_nodup (p : Route G) : (routeArcs p).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [routeArcs_physical]
  exact Gamma.edges_nodup _ p.walksTo p.simple

theorem routeArcs_length (p : Route G) : (routeArcs p).length≤G.nE := by
  have nd := Gamma.edges_nodup _ p.walksTo p.simple
  simpa [routeArcs,List.length_map] using (List.Nodup.length_le_card nd)

private theorem route_div (p : Route G) (z : Nat) (v) :
    divergence (tail G) (head G) (fun a=>if a∈routeArcs p then (z:ℤ) else 0) v =
      netValue (G.source p.commodity) (G.target p.commodity) z v := by
  obtain ⟨w,eq⟩ := orientation p.steps p.walksTo
  convert div_path w (eq.symm ▸ p.simple) z v using 2
  funext a
  by_cases h : a∈routeArcs p <;> simp_all [routeArcs]

private theorem opposite {e : Fin G.nE} (xs : List (Arc G)) (nd : (xs.map Prod.fst).Nodup) :
    (e,false)∈xs → (e,true)∈xs → False := by
  intro hf ht
  have eq := List.inj_on_of_nodup_map nd hf ht rfl
  exact Bool.noConfusion (congrArg Prod.snd eq)

private theorem uses_parts (p : Route G) (e : Fin G.nE) (z : Nat) :
    (if (e,false)∈routeArcs p then z else 0)+(if (e,true)∈routeArcs p then z else 0) =
    if p.uses e then z else 0 := by
  have same := routeArcs_physical p
  have fresh : ((routeArcs p).map Prod.fst).Nodup := same.symm ▸ Gamma.edges_nodup _ p.walksTo p.simple
  have used : p.uses e=true ↔ (e,false)∈routeArcs p ∨ (e,true)∈routeArcs p := by
    rw [Route.uses,List.contains_iff_mem,←same]
    constructor
    · intro h
      obtain ⟨⟨i,b⟩,hi,rfl⟩ := List.mem_map.mp h
      cases b <;> simp [hi]
    · rintro (h|h) <;> exact List.mem_map_of_mem h
  by_cases hf : (e,false)∈routeArcs p <;> by_cases ht : (e,true)∈routeArcs p
  · exact False.elim (opposite _ fresh hf ht)
  all_goals simp [hf,ht,used]

def count : NatStock G → Commodity → Arc G → Nat
  | [],_,_ => 0
  | (p,z)::xs,k,a =>
    (if p.commodity=k then (if a∈routeArcs p then z else 0) else 0)+count xs k a

private theorem count_div (F : NatStock G) (k : Commodity) (v : Fin G.nV) :
    divergence (tail G) (head G) (fun a=>(count F k a:ℤ)) v =
    netValue (G.source k) (G.target k) (F.amount k) v := by
  induction F with
  | nil => simp [count,divergence,netValue]
  | cons x xs ih =>
    obtain ⟨p,z⟩ := x
    simp only [count,Nat.cast_add,div_add,ih]
    by_cases hk : p.commodity=k
    · subst k
      simp only [if_true,Nat.cast_ite,Nat.cast_zero,route_div,NatStock.amount,
        Stock.amount,Stock.weightWhere,decide_true,if_pos]
      by_cases hs : G.source p.commodity=v <;> by_cases ht : G.target p.commodity=v <;>
        simp [netValue,hs,ht,Nat.cast_add]
      all_goals omega
    · simp [hk,divergence,NatStock.amount,Stock.amount,Stock.weightWhere]

private theorem sum_add (ks : List Commodity) (f g : Commodity → Nat) :
    (ks.map (fun k=>f k+g k)).sum=(ks.map f).sum+(ks.map g).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih];omega

private theorem sum_one (j : Commodity) (z : Nat) :
    (Commodity.all.map fun k=>if j=k then z else 0).sum=z := by
  obtain ⟨side,pair⟩ := j
  cases side <;> cases pair <;> simp [Commodity.all]

private theorem count_load (F : NatStock G) (e : Fin G.nE) :
    (Commodity.all.map fun k=>count F k (e,false)+count F k (e,true)).sum=F.load e := by
  induction F with
  | nil => simp [count,Commodity.all]
  | cons x xs ih =>
    obtain ⟨p,z⟩ := x
    let u := if p.uses e then z else 0
    have sep (k : Commodity) :
        count ((p,z)::xs) k (e,false)+count ((p,z)::xs) k (e,true) =
        (if p.commodity=k then u else 0)+(count xs k (e,false)+count xs k (e,true)) := by
      by_cases hk : p.commodity=k
      · have eq := uses_parts p e z
        simp only [count,hk,if_true,u]
        omega
      · simp [count,hk]
    simp_rw [sep]
    rw [sum_add,sum_one,ih]
    rfl

/-- The induced arc point has denominator two even for arbitrarily large
natural multiplicities. Its construction uses the supplied physical edge IDs. -/
def point (F : NatStock G) (quota : ∀k,F.amount k=2*G.demand k)
    (cap : ∀e,F.load e≤2*G.capacity e) : ArcPoint G where
  denominator := 2
  positive := by decide
  numerator := count F
  balance k v := by rw [count_div,quota]
  capacity e := (count_load F e).le.trans (cap e)

structure Result (G : Instance) where
  paths : NatStock G
  amount : ∀k,paths.amount k=2*G.demand k
  load : ∀e,paths.load e≤2*G.capacity e
  records : paths.length≤12*G.nE

def repack (F : NatStock G) (quota : ∀k,F.amount k=2*G.demand k)
    (cap : ∀e,F.load e≤2*G.capacity e) : Result G :=
  let P := point F quota cap
  ⟨scaled G P,all_amount G P,all_load G P,by simpa [stock] using stock_length G P⟩

end Multiflow.AlgorithmArithmetic.Repack
