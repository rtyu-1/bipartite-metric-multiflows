import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerTraffic

/-! The two opposite nominations at an ABB corner constrain one saturated stock.
Their geodesics exclude transit on the active port and identify the two roots
of a transit path between the inactive ports. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed SplitMetric Rooted Finset
open private chain framed edge_on from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private cut_oriented from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourDestinations
open private real_shape measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem edge (i : Fin 3) : (ports D).edge (ordinaryPort i) = D.arm (port i) := by
  fin_cases i <;> rfl

private def picked (s t : Terminal n m) (i j : Fin 3) := if i=j then s else t

private theorem barrier_pin (S : SingleArm D s) (t : Terminal n m) (i j : Fin 3) :
    (restoredPin S (barrierRow s t i) (natural s)).val ((ports D).neighbor (ordinaryPort j)) =
      natural (picked s t i j) := by
  rw [S.restored_neighbor]
  by_cases h : i=j <;> simp [barrierRow,barrier,picked,h]

private theorem opposite_sharp (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (cap : ∀ l, load F (D.arm (port l)) ≤ 1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (b : Terminal n m) (opp : dist s b=1) (sharp : S.price (barrierRow s b i) = -2) :
    load F (D.arm (port j)) = 1/2 ∧ load F (D.arm (port k)) = 1/2 ∧
    ∀ a ∈ F, 0<a.2 → pathLength (lengthOf (restoredPin S (barrierRow s b i) (natural s)).val) a.1 =
      (dist a.1.src a.1.dst : ℝ) := by
  let U := barrierRow s b i
  have g := S.loaded_star F valid sat U (natural s)
  have all : (S.price U : ℝ) + loadedStar (D:=D) (s:=s) F U (natural s) =
      -2 + 2*load F (D.arm (port j)) + 2*load F (D.arm (port k)) := by
    rw [loaded_barrier_star F s b i j k ij ik jk,opp,edge,edge]
    change ((S.price (barrierRow s b i) : ℤ) : ℝ) + _ = _
    rw [sharp]; push_cast; ring
  have h := g.1
  rw [all] at h
  have hj := cap j
  have hk := cap k
  exact ⟨by linarith,by linarith,(g.2 (all.trans (by linarith))).1⟩

private theorem prefix_bound (S : SingleArm D s) (i : Fin 3) (t : Terminal n m) (p : Route B.G)
    (l r : Fin 3) (T : Through (P:=ports D) (s:=B.G.terminal p.src) (t:=B.G.terminal p.dst)
      p.steps (ordinaryPort l) (ordinaryPort r))
    (geo : pathLength (lengthOf (restoredPin S (barrierRow s t i) (natural s)).val) p = dist p.src p.dst) :
    dist p.src (picked s t i l) + dist s (picked s t i l) + dist s (picked s t i r) +
      dist (picked s t i r) p.dst ≤ dist p.src p.dst := by
  let f := restoredPin S (barrierRow s t i) (natural s)
  have total := framed f p geo
  have stages : pathSum (edgeMetric f) p.steps = pathSum (edgeMetric f) T.head +
      edgeMetric f ((ports D).edge (ordinaryPort l)) + edgeMetric f ((ports D).edge (ordinaryPort r)) +
      pathSum (edgeMetric f) T.tail := by
    unfold pathSum; rw [T.list_eq]; simp [List.map_append,add_assoc]
  rw [stages,edge_on,edge_on] at total
  have lo := chain f T.head T.left
  have hi := chain f T.tail T.right
  have center : f.val (ports D).center = natural s := D.atSite_here ..
  have left : f.val ((ports D).neighbor (ordinaryPort l)) = natural (picked s t i l) := barrier_pin ..
  have right : f.val ((ports D).neighbor (ordinaryPort r)) = natural (picked s t i r) := barrier_pin ..
  rw [f.property,left] at lo
  rw [f.property,right] at hi
  rw [center,left,right] at total
  simp only [d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] at lo hi total
  exact_mod_cast (show (dist p.src (picked s t i l) : ℝ) + dist s (picked s t i l) + dist s (picked s t i r) +
      dist (picked s t i r) p.dst ≤ dist p.src p.dst by linarith only [lo,hi,total])

private theorem ordinaryPort_inj : Function.Injective ordinaryPort := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  simp only [ordinaryPort,Nat.add_left_inj] at e
  omega

private theorem dist_zero {a b : Terminal n m} (eq : dist a b=0) : a=b := by
  cases a <;> cases b <;> simp_all [dist]

private theorem exchange (s b d a z : Terminal n m) (sb : dist s b=1) (sd : dist s d=1)
    (az : dist a z=2) (left : dist a s+dist b z≤1) (right : dist a d+dist s z≤1) : a=d ∧ z=b := by
  have mirror (x y : Terminal n m) : dist x y=dist y x := by cases x <;> cases y <;> simp [dist,eq_comm]
  by_cases hs : a=s
  · subst a; rw [sd,az] at right; omega
  by_cases hz : z=s
  · subst z; rw [show dist b s=1 from (mirror _ _).trans sb,az] at left; omega
  have hn : dist a s≠0 := fun h => hs (dist_zero h)
  have hm : dist s z≠0 := fun h => hz (dist_zero h).symm
  exact ⟨dist_zero (by omega),(dist_zero (a:=b) (b:=z) (by omega)).symm⟩

/-- A positive path at an ABB all-half corner can use the active ordinary
port only together with the true arm. Along a transit between the inactive
ports its actual endpoint at each end is the other port's nomination. -/
theorem SingleArm.abb_positive_turns (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (cap : ∀ l, load F (D.arm (port l)) ≤ 1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (b d : Terminal n m)
    (sb : dist s b=1) (sd : dist s d=1) (hb : S.price (barrierRow s b j) = -2)
    (hd : S.price (barrierRow s d k) = -2) :
    (∀ l, load F (D.arm (port l)) = 1/2) ∧
    ∀ a ∈ F, 0<a.2 →
      (a.1.uses (D.arm (port i)) = true → a.1.uses (D.arm (0,false)) = true) ∧
      (∀ _ : Through (P:=ports D) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst)
        a.1.steps (ordinaryPort j) (ordinaryPort k), a.1.src=d ∧ a.1.dst=b) ∧
      (∀ _ : Through (P:=ports D) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst)
        a.1.steps (ordinaryPort k) (ordinaryPort j), a.1.src=b ∧ a.1.dst=d) := by
  obtain ⟨hi,hk,first⟩ := opposite_sharp S F valid sat cap j i k ij.symm jk ik b sb hb
  obtain ⟨_,hj,second⟩ := opposite_sharp S F valid sat cap k i j ik.symm jk.symm ij d sd hd
  have names : ∀ x : Fin 3, x=i ∨ x=j ∨ x=k := by
    intro x; by_contra! h; have := i.isLt; have := j.isLt; have := k.isLt; have := x.isLt
    simp only [ne_eq,Fin.ext_iff] at *; omega
  refine ⟨fun x => by rcases names x with rfl|rfl|rfl <;> assumption,?_⟩
  intro a ha pos
  let p := a.1
  have two : dist p.src p.dst=2 := sat.2 a ha pos
  have avoid (t : Terminal n m) (w l r : Fin 3) (wl : w ≠ l) (wr : w ≠ r)
      (opp : dist s t=1)
      (geo : pathLength (lengthOf (restoredPin S (barrierRow s t w) (natural s)).val) p=dist p.src p.dst)
      (T : Through (P:=ports D) (s:=B.G.terminal p.src) (t:=B.G.terminal p.dst)
        p.steps (ordinaryPort l) (ordinaryPort r)) : False := by
    have tr := prefix_bound S w t p l r T geo
    simp only [picked,if_neg wl,if_neg wr,opp,two] at tr
    exact p.distinct ((dist_zero (a:=p.src) (b:=t) (by omega)).trans (dist_zero (by omega)))
  have disjoint (other w : Fin 3) (io : i≠other) (wi : w≠i) (wo : w≠other) (t : Terminal n m)
      (opp : dist s t=1)
      (geo : pathLength (lengthOf (restoredPin S (barrierRow s t w) (natural s)).val) p=dist p.src p.dst)
      (use : mark (ports D) p (ordinaryPort i)=true) : mark (ports D) p (ordinaryPort other)≠true := by
    intro use2
    rcases cut_oriented D B.one p _ _ (fun eq => io (ordinaryPort_inj eq)) use use2 with ⟨⟨T⟩⟩|⟨⟨T⟩⟩
    · exact avoid t w i other wi wo opp geo T
    · exact avoid t w other i wo wi opp geo T
  have zero (x : Terminal n m) : dist x x=0 := by cases x <;> simp [dist]
  refine ⟨?_,?_,?_⟩
  · intro use
    have hit : mark (ports D) p (ordinaryPort i)=true := by simpa [mark,edge,p] using use
    have noJ := disjoint j k ij ik.symm jk.symm d sd (second a ha pos) hit
    have noK := disjoint k j ik ij.symm jk b sb (first a ha pos) hit
    have form := real_shape D B.one p
    have table : ∀ (x l r : Fin 3), x≠l → x≠r → l≠r → ∀ y : Fin 4 → Bool, shape y →
        y (ordinaryPort x)=true → y (ordinaryPort l)≠true → y (ordinaryPort r)≠true → y 0=true := by
      intro x l r xl xr lr
      fin_cases x <;> fin_cases l <;> fin_cases r <;> first | contradiction | (unfold shape; decide +kernel)
    exact table i j k ij ik jk _ form hit noJ noK
  · intro T
    have h := prefix_bound S j b p j k T (first a ha pos)
    have g := prefix_bound S k d p j k T (second a ha pos)
    simp [picked,jk,jk.symm,zero,sb,sd,two] at h g
    exact exchange s b d p.src p.dst sb sd two (by omega) (by omega)
  · intro T
    have h := prefix_bound S j b p k j T (first a ha pos)
    have g := prefix_bound S k d p k j T (second a ha pos)
    simp [picked,jk,jk.symm,zero,sb,sd,two] at h g
    exact exchange s d b p.src p.dst sd sb two (by omega) (by omega)

private theorem turn_accounts (x : Mask) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (form : shape x) (pure : x (ordinaryPort i)=true → x 0=true) :
    let I := ordinaryPort i
    let J := ordinaryPort j
    let K := ordinaryPort k
    single x 0 = double x 0 I + double x 0 J + double x 0 K ∧
    single x I = double x 0 I ∧ single x J = double x 0 J + double x J K ∧
      single x K = double x 0 K + double x J K := by
  let one (y : Fin 4 → Bool) (a : Fin 4) := if y a then (1:ℕ) else 0
  let both (y : Fin 4 → Bool) (a b : Fin 4) := if y a && y b then (1:ℕ) else 0
  have finite : ∀ (a b c : Fin 3), a≠b → a≠c → b≠c → ∀ y : Fin 4 → Bool, shape y →
      (y (ordinaryPort a)=true → y 0=true) →
      one y 0 = both y 0 (ordinaryPort a) + both y 0 (ordinaryPort b) + both y 0 (ordinaryPort c) ∧
      one y (ordinaryPort a) = both y 0 (ordinaryPort a) ∧
      one y (ordinaryPort b) = both y 0 (ordinaryPort b) + both y (ordinaryPort b) (ordinaryPort c) ∧
      one y (ordinaryPort c) = both y 0 (ordinaryPort c) + both y (ordinaryPort b) (ordinaryPort c) := by
    intro a b c ab ac bc
    dsimp only [one,both]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | (unfold shape; decide +kernel)
  obtain ⟨a,b,c,d⟩ := finite i j k ij ik jk x form pure
  have hs (u) : single x u = (one x u : ℝ) := by cases h : x u <;> simp [single,one,h]
  have hd (u v) : double x u v = (both x u v : ℝ) := by cases hu : x u <;> cases hv : x v <;> simp [double,both,hu,hv]
  dsimp only
  simp only [hs,hd]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c,by exact_mod_cast d⟩

/-- The true arm sends one half to the active port and one quarter to
each inactive port. The remaining quarter turns between the inactive ports. -/
theorem SingleArm.abb_turn_masses (S : SingleArm D s) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (cap : ∀ l, load F (D.arm (port l)) ≤ 1/2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (b d : Terminal n m)
    (sb : dist s b=1) (sd : dist s d=1) (hb : S.price (barrierRow s b j) = -2)
    (hd : S.price (barrierRow s d k) = -2) :
    mass F (ports D) 0 (ordinaryPort i) = 1/2 ∧ mass F (ports D) 0 (ordinaryPort j) = 1/4 ∧
    mass F (ports D) 0 (ordinaryPort k) = 1/4 ∧ mass F (ports D) (ordinaryPort j) (ordinaryPort k) = 1/4 := by
  let P := ports D
  obtain ⟨loads,paths⟩ := S.abb_positive_turns F valid sat cap i j k ij ik jk b d sb sd hb hd
  have full : load F (P.edge 0) = 1 := by
    have e := D.joined (0,false)
    rw [S.root] at e
    have inc : (B.G.edge (P.edge 0)).1 = B.G.terminal s ∨ (B.G.edge (P.edge 0)).2 = B.G.terminal s := by
      rcases e with e|e <;> simp [P,ports,slot,e]
    exact (incident_full_of_terminalLoad valid s (sat.1 s) _ inc).trans (by rw [B.one]; norm_num)
  have accounts (a) (ha : a∈F) (pos : 0<a.2) :=
    turn_accounts (mark P a.1) i j k ij ik jk (real_shape D B.one a.1)
      (fun hit => (paths a ha pos).1 (by simpa [mark,P,edge] using hit))
  let one (u) (p : Route B.G) := single (mark P p) u
  let both (u w) (p : Route B.G) := double (mark P p) u w
  have bill_eq (f g : Route B.G → ℝ) (eq : ∀ a∈F, 0<a.2 → f a.1=g a.1) : bill F f = bill F g :=
    (bill_mono_on F valid.1 f g (fun a h w => (eq a h w).le)).antisymm
      (bill_mono_on F valid.1 g f (fun a h w => (eq a h w).ge))
  let I := ordinaryPort i
  let J := ordinaryPort j
  let K := ordinaryPort k
  have a := bill_eq (one 0) (fun p => both 0 I p+both 0 J p+both 0 K p)
    (fun z h w => (accounts z h w).1)
  have e := bill_eq (one I) (both 0 I) (fun z h w => (accounts z h w).2.1)
  have f := bill_eq (one J) (fun p => both 0 J p + both J K p) (fun z h w => (accounts z h w).2.2.1)
  have g := bill_eq (one K) (fun p => both 0 K p + both J K p) (fun z h w => (accounts z h w).2.2.2)
  have collected (u) : bill F (one u) = load F (P.edge u) := measure_port ..
  have paired (u w) : bill F (both u w) = mass F P u w := rfl
  have half (u) : load F (P.edge (ordinaryPort u)) = 1/2 := (edge u) ▸ loads u
  simp only [bill_add,collected,paired,I,J,K,half,full] at a e f g
  change mass F P 0 _ = _ ∧ mass F P 0 _ = _ ∧ mass F P 0 _ = _ ∧ mass F P _ _ = _
  exact ⟨by linarith only [e],by linarith only [a,e,f,g],by linarith only [a,e,f,g],by linarith only [a,e,f,g]⟩

end
end Multiflow.DoubleClique.Island.ExteriorPrice
