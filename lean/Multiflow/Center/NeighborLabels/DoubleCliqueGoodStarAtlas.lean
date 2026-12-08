import Multiflow.Center.Matchings.DoubleCliquePhysicalInactiveEdge
import Multiflow.Center.Configuration.DoubleCliqueCenterTerminalCount

/-! Physical edge and endpoint data obtained by choosing a single AAA
or ABB witness at each ordinary vertex of the same graph. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
open private other port_inj from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open scoped Classical
variable {n m : ℕ} {B : CenterCase n m centerOrigin}

abbrev OrdinaryVertex (B : CenterCase n m centerOrigin) := {v : Fin B.G.nV // CutParity.Ordinary B.G v}

/-- A physical single-arm star with either three or one active nominations. -/
structure GoodStar (B : CenterCase n m centerOrigin) (v : Fin B.G.nV) where
  D : FourFork B.G B.c v
  s : Terminal n m
  S : SingleArm D s
  W : NaturalArmWitnesses S
  count : (Finset.univ.filter (fun i => dist s (W.root i)=2)).card ∈ ({1,3} : Finset ℕ)

namespace GoodStar
variable {v : Fin B.G.nV} (H : GoodStar B v)

def activePorts : Finset (Fin 3) := Finset.univ.filter (fun i => dist H.s (H.W.root i)=2)

theorem degree : H.activePorts.card=3 ∨ H.activePorts.card=1 := by
  have h := H.count
  simpa [activePorts,or_comm] using h

theorem at_inactive (j : Fin 3) (bj : dist H.s (H.W.root j)=1) :
    ∃ i k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ dist H.s (H.W.root i)=2 ∧ dist H.s (H.W.root k)=1 := by
  let bits (u : Fin 3) := decide (dist H.s (H.W.root u)=2)
  have cnt : (Finset.univ.filter (fun u => bits u=true)).card ∈ ({1,3} : Finset ℕ) := by simpa [bits] using H.count
  have atJ : bits j=false := by simp [bits,bj]
  have finite := (by decide +kernel : ∀ (b : Fin 3 → Bool), (Finset.univ.filter (fun u => b u=true)).card ∈ ({1,3}:Finset ℕ) →
    ∀ j, b j=false → ∃ i k, i≠j ∧ i≠k ∧ j≠k ∧ b i=true ∧ b k=false) bits cnt j atJ
  obtain ⟨i,k,ij,ik,jk,on,off⟩ := finite
  exact ⟨i,k,ij,ik,jk,by simpa [bits] using on,(H.W.root_distance_cases k).resolve_right (by simpa [bits] using off)⟩

end GoodStar

abbrev GoodStarAtlas (B : CenterCase n m centerOrigin) := (u : OrdinaryVertex B) → GoodStar B u.val

namespace GoodStarAtlas
variable (A : GoodStarAtlas B)

def arm : OrdinaryVertex B ↪ Fin B.G.nE where
  toFun u := (A u).D.arm (0,false)
  inj' := by
    intro u v eq
    change (A u).D.arm (0,false) = (A v).D.arm (0,false) at eq
    apply Subtype.ext
    exact (TerminalArmEdge.unique_site u.property v.property
      ((A u).S.root ▸ (A u).D.joined (0,false)) (by rw [eq]; exact (A v).S.root ▸ (A v).D.joined (0,false))).1

theorem arm_join (u : OrdinaryVertex B) : B.G.Joins (A.arm u) u.val (B.G.terminal (A u).s) :=
  (A u).S.root ▸ (A u).D.joined (0,false)

theorem port_nonarm (u : OrdinaryVertex B) (i : Fin 3) : (A u).D.arm (port i) ∉ Set.range A.arm := by
  rintro ⟨x,eq⟩
  have o := (A u).S.ordinary _ (other i)
  have h := (A u).D.joined (port i)
  have k := eq ▸ A.arm_join x
  rcases h with h|h <;> rcases k with k|k
  · exact o _ (congrArg Prod.snd (h.symm.trans k))
  · exact u.property _ (congrArg Prod.fst (h.symm.trans k))
  · exact u.property _ (congrArg Prod.snd (h.symm.trans k))
  · exact o _ (congrArg Prod.fst (h.symm.trans k))

private theorem terminal_arm {e : Fin B.G.nE} {u : Fin B.G.nV} {t : Terminal n m}
    (join : B.G.Joins e u (B.G.terminal t)) : e ∈ Set.range A.arm := by
  have ord : CutParity.Ordinary B.G u := by
    intro s eq
    have zero := B.noDirect e s t (eq ▸ join)
    rw [B.one] at zero
    contradiction
  let v : OrdinaryVertex B := ⟨u,ord⟩
  obtain ⟨i,hi⟩ := (A v).D.cover e (by rw [B.one]; decide) (incident join)
  have same : (A v).D.neighbor i=B.G.terminal t := neighbor_unique ((A v).D.joined i) (hi ▸ join)
  have root : i=(0,false) := by by_contra ne; exact (A v).S.ordinary _ ne _ same
  subst i
  exact ⟨v,hi⟩

private def side (e : Fin B.G.nE) (b : Bool) : Fin B.G.nV :=
  if b then (B.G.edge e).2 else (B.G.edge e).1

def endpoint (e : Fin B.G.nE) (h : e∉Set.range A.arm) (b : Bool) : OrdinaryVertex B :=
  ⟨side e b, by
    intro t eq
    apply h
    cases b with
    | false => exact A.terminal_arm (u:=(B.G.edge e).2) (t:=t) (Or.inr (Prod.ext eq rfl))
    | true => exact A.terminal_arm (u:=(B.G.edge e).1) (t:=t) (Or.inl (Prod.ext rfl eq))⟩

theorem join (e) (h : e∉Set.range A.arm) :
    B.G.Joins e (A.endpoint e h false).val (A.endpoint e h true).val := Or.inl rfl

private theorem slots (p : FourPorts) (ne : p≠(0,false)) : ∃ i, port i=p :=
  (by decide +kernel : ∀ p : FourPorts, p≠(0,false) → ∃ i, port i=p) p ne

theorem cover_port (e) (h : e∉Set.range A.arm) (u : OrdinaryVertex B) :
    (u=A.endpoint e h false ∨ u=A.endpoint e h true) ↔ ∃ i : Fin 3, (A u).D.arm (port i)=e := by
  constructor
  · intro hit
    obtain ⟨p,pe⟩ := (A u).D.cover e (by rw [B.one]; decide)
      (hit.elim (fun h => Or.inl (congrArg Subtype.val h).symm) (fun h => Or.inr (congrArg Subtype.val h).symm))
    have ne : p≠(0,false) := fun eq => h ⟨u,by subst p; exact pe⟩
    obtain ⟨i,rfl⟩ := slots p ne
    exact ⟨i,pe⟩
  · rintro ⟨i,ei⟩
    have hit := incident (ei ▸ (A u).D.joined (port i))
    exact hit.elim (fun h => Or.inl (Subtype.ext h.symm)) (fun h => Or.inr (Subtype.ext h.symm))

theorem apart (e) (h : e∉Set.range A.arm) : A.endpoint e h false≠A.endpoint e h true := by
  let u := A.endpoint e h false
  obtain ⟨i,hit⟩ := (A.cover_port e h u).mp (Or.inl rfl)
  have path := (A u).D.joined (port i)
  rw [hit] at path
  have same := neighbor_unique path (A.join e h)
  exact fun eq => (A u).D.away _ (same.trans (congrArg Subtype.val eq).symm)

noncomputable def active (e : Fin B.G.nE) : Bool :=
  if h : e∈Set.range A.arm then false else decide (dist (A (A.endpoint e h false)).s (A (A.endpoint e h true)).s=2)

theorem classes (e) (h : e∉Set.range A.arm) : A.active e=true ↔
    dist (A (A.endpoint e h false)).s (A (A.endpoint e h true)).s=2 := by simp [active,h]

private theorem port_at {e : Fin B.G.nE} {u v : OrdinaryVertex B} (j : B.G.Joins e u.val v.val) :
    ∃ i : Fin 3, (A u).D.arm (port i)=e ∧ (A u).D.neighbor (port i)=v.val := by
  obtain ⟨p,pe⟩ := (A u).D.cover e (by rw [B.one]; decide) (incident j)
  have proj := (A u).D.joined p
  rw [pe] at proj
  have near := neighbor_unique proj j
  have ne : p≠(0,false) := by rintro rfl; exact v.property _ (near.symm.trans (A u).S.root)
  obtain ⟨i,rfl⟩ := slots p ne
  exact ⟨i,pe,near⟩

private theorem ordered_dist {e : Fin B.G.nE} {u v : OrdinaryVertex B} (j : B.G.Joins e u.val v.val)
    (h : e∉Set.range A.arm) : (A.active e=true ↔ dist (A u).s (A v).s=2) := by
  have sym (s t : Terminal n m) : dist s t=dist t s := by exact_mod_cast NeighborBounds.sym s t
  have flip : A.endpoint e h false=u ∧ A.endpoint e h true=v ∨
      A.endpoint e h false=v ∧ A.endpoint e h true=u := by
    rcases j with eq|eq
    · exact Or.inl ⟨Subtype.ext (congrArg Prod.fst eq),Subtype.ext (congrArg Prod.snd eq)⟩
    · exact Or.inr ⟨Subtype.ext (congrArg Prod.fst eq),Subtype.ext (congrArg Prod.snd eq)⟩
  rw [A.classes e h]
  rcases flip with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · rw [sym]

variable (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)

include hn hm dual

private theorem distances {u v : OrdinaryVertex B} (i : Fin 3)
    (across : (A u).D.neighbor (port i)=v.val) : dist (A u).s (A v).s=dist (A u).s ((A u).W.root i) := by
  have hit := (A u).D.joined (port i)
  rw [across] at hit
  obtain ⟨p,_,back⟩ := A.port_at hit.symm
  let W := (A u).W
  let V := (A v).W
  rcases W.root_distance_cases i with off|on
  · obtain ⟨a,k,ai,ak,ik,act,dk⟩ := (A u).at_inactive i off
    have t := (W.abb_inactive_direction V hn hm dual a i k p ai ak ik act off dk across back).1
    rw [t,dk,off]
  · rw [(W.active_reciprocity V hn hm dual i p on across back).2.1]

theorem port_active (u : OrdinaryVertex B) (i : Fin 3) :
    A.active ((A u).D.arm (port i))=true ↔ i∈(A u).activePorts := by
  let v : OrdinaryVertex B := ⟨_,(A u).S.ordinary _ (other i)⟩
  have j : B.G.Joins _ u.val v.val := (A u).D.joined (port i)
  rw [A.ordered_dist j (A.port_nonarm u i), A.distances hn hm dual (v:=v) i rfl]
  simp [GoodStar.activePorts]

theorem inactive_roots (e) (h : e∉Set.range A.arm) (off : A.active e=false) :
    dist (A (A.endpoint e h false)).s (A (A.endpoint e h true)).s=1 := by
  obtain ⟨i,_,across⟩ := A.port_at (A.join e h)
  have eq := A.distances hn hm dual i across
  have no : dist (A (A.endpoint e h false)).s (A (A.endpoint e h true)).s≠2 :=
    fun t => Bool.noConfusion (off.symm.trans ((A.classes e h).mpr t))
  rw [eq] at no ⊢
  exact ((A _).W.root_distance_cases _).resolve_right no

theorem inactive_site (e) (h : e∉Set.range A.arm) (off : A.active e=false) (b : Bool) :
    (A (A.endpoint e h b)).activePorts.card=1 := by
  let u := A.endpoint e h b
  have hit : u=A.endpoint e h false ∨ u=A.endpoint e h true := by cases b <;> simp [u]
  obtain ⟨i,ei⟩ := (A.cover_port e h u).mp hit
  have missing : i∉(A u).activePorts := by
    intro mem
    have yes := (A.port_active hn hm dual u i).2 mem
    rw [ei,off] at yes
    contradiction
  apply (A u).degree.resolve_left
  intro full
  have all : (A u).activePorts=Finset.univ := Finset.eq_univ_of_card _ (by simpa using full)
  exact missing (all ▸ Finset.mem_univ i)

theorem two_neighbors {u v w : OrdinaryVertex B} {e f : Fin B.G.nE} (ne : e≠f)
    (off : A.active e=false) (off' : A.active f=false)
    (a : B.G.Joins e v.val u.val) (b : B.G.Joins f v.val w.val) : (A u).s≠(A w).s := by
  obtain ⟨j,je,across⟩ := A.port_at a
  obtain ⟨k,kf,across'⟩ := A.port_at b
  obtain ⟨p,_,back⟩ := A.port_at a.symm
  obtain ⟨q,_,back'⟩ := A.port_at b.symm
  let W := (A v).W
  have offport (l : Fin 3) (off : A.active ((A v).D.arm (port l))=false) : dist (A v).s (W.root l)=1 := by
    apply (W.root_distance_cases l).resolve_right
    intro x
    have on := (A.port_active hn hm dual v l).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l,x⟩)
    rw [off] at on
    contradiction
  have bj := offport j (je ▸ off)
  have dk := offport k (kf ▸ off')
  have jk : j≠k := by rintro rfl; exact ne (je.symm.trans kf)
  obtain ⟨i,_,ij,_,_,act,_⟩ := (A v).at_inactive j bj
  have ik : i≠k := by rintro rfl; change dist (A v).s (W.root i)=2 at act; omega
  have ru := (W.abb_inactive_direction (A u).W hn hm dual i j k p ij ik jk act bj dk across back).1
  have rw' := (W.abb_inactive_direction (A w).W hn hm dual i k j q ik ij jk.symm act dk bj across' back').1
  rw [ru,rw']
  intro eq
  exact W.table.distinct_opposite j k jk bj rfl (by rw [eq])

end GoodStarAtlas
end Karzanov.DoubleClique
