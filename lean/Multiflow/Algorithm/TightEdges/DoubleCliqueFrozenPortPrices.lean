import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenProfile
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledRoutes

/-! Identify the active root of a frozen boundary port from one maximizing
pinned labeling of its physical edge. The sum over all minimum labels is
used in proofs only. -/
namespace Multiflow.DoubleClique.Island.Frozen.PortPrices
open PortGeometry CutParity CutParity.Recovery EdgePriceQuery OptimizedPricing
open private terminalAt terminalAt_root terminalAt_none labels from Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledRoutes
open private center_label_at center_not_cross center_cost from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryFees
variable {n m : ℕ} {G : Network n m}

def pin (hn : 0<n) (hm : 0<m) (c : Fin G.nE → Nat) (e : Fin G.nE) : Pinned G :=
  BoundedQuery.labels hn hm (probe c e)

private theorem pin_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → Nat) (e : Fin G.nE)
    (live : 0 < c e) (priced : 0 < cutLength c e) :
    pin hn hm c e ∈ minimizers G c ∧ 0 < edgeLength (pin hn hm c e) e := by
  have ex := BoundedQuery.exact_value (G:=G) hn hm
  have ⟨best,eq,_⟩ := readPrice_correct _ ex c e live (BoundedQuery.labels_minimize hn hm (probe c e))
  exact ⟨best,eq ▸ (readPrice_positive_iff _ ex c e live).mpr priced⟩

private theorem edge_eq {e u v} (f : Pinned G) (h : G.Joins e u v) :
    edgeLength f e = siteDist (f.val u) (f.val v) := by
  rcases h with h|h
  · simp [edgeLength,h]
  · simp [edgeLength,h,siteDist_symm]

private theorem equality_at {c : Fin G.nE → Nat} {e u v} (root : Terminal n m)
    (joins : G.Joins e u v) (eq : rootHeight c root v = rootHeight c root u + cutLength c e)
    (f : Pinned G) (hf : f ∈ minimizers G c) :
    siteDist (natural root) (f.val v) = siteDist (natural root) (f.val u) + edgeLength f e := by
  classical
  have le (g : Pinned G) (_ : g ∈ minimizers G c) :
      siteDist (natural root) (g.val v) ≤ siteDist (natural root) (g.val u) + edgeLength g e := by
    rw [edge_eq g joins]
    exact siteDist_triangle _ _ _
  apply (Finset.sum_eq_sum_iff_of_le le).mp _ f hf
  simpa only [Finset.sum_add_distrib] using eq

private def color (G : Network n m) (v : Fin G.nV) (copy : Bool) :=
  ((terminalAt G v).map terminalBlue).getD (!copy)

private theorem color_eq (v : Fin G.nV) (copy : Bool) : color G v copy = actualColor G v copy := by
  by_cases h : ∃ t, v = G.terminal t
  · obtain ⟨t,rfl⟩ := h
    simp [color,terminalAt_root,actualColor_terminal]
  · rw [actualColor_ordinary (fun t eq => h ⟨t,eq⟩)]
    simp [color,terminalAt_none G h]

private def nearest (f : Pinned G) (v : Fin G.nV) (b : Bool) (fallback : Terminal n m) :=
  ((labels (n:=n) (m:=m)).find? fun t => decide (terminalBlue t=b ∧ siteDist (natural t) (f.val v)<2)).getD fallback

private theorem near_unique (p : Site n m) {s t : Terminal n m}
    (color : terminalBlue s = terminalBlue t) (a : siteDist (natural s) p<2)
    (b : siteDist (natural t) p<2) : s=t := by
  by_contra ne
  have apart : dist s t = 2 := by cases s <;> cases t <;> simp_all [terminalBlue,dist]
  have z := siteDist_triangle (natural s) p (natural t)
  rw [natural_distance,apart,siteDist_symm p (natural t)] at z
  omega

private theorem nearest_of {f : Pinned G} {v : Fin G.nV} {t : Terminal n m} (fallback : Terminal n m)
    (b : Bool) (col : terminalBlue t=b) (small : siteDist (natural t) (f.val v)<2) :
    nearest f v b fallback=t := by
  have mem : t ∈ labels (n:=n) (m:=m) := by cases t <;> simp [labels]
  unfold nearest
  cases h : (labels (n:=n) (m:=m)).find? _ with
  | none =>
    have bad := List.find?_eq_none.mp h t mem
    simp [col,small] at bad
  | some z =>
    have test := of_decide_eq_true (List.find?_some (p:=fun t => decide
      (terminalBlue t=b ∧ siteDist (natural t) (f.val v)<2)) h)
    exact near_unique _ (test.1.trans col.symm) test.2 small

def centerBank (f : Pinned G) (U : Finset (Fin G.nV)) (fallback : Terminal n m)
    (e : Fin G.nE) (copy : Bool) : Terminal n m :=
  let outside := (gates U e).2
  nearest f outside (color G outside copy) fallback

def midpointBank (f : Pinned G) (U : Finset (Fin G.nV)) (a : Fin n) (d : Fin m)
    (e : Fin G.nE) (copy : Bool) : Terminal 2 2 :=
  let ends := gates U e
  let b := color G ends.2 copy
  let s := natural (owner b a d)
  bankTerminal b (decide (siteDist s (f.val ends.2) < siteDist s (f.val ends.1)))

private theorem center_cross {c : Fin G.nE → Nat} {b e u v s t base}
    (cross : Crossing c b e u v s t) (joins : G.Joins e u v)
    (center : ∀ f ∈ minimizers G c, f.val base = .center)
    (inside : u ∈ zeroComponent G c base) (f : Pinned G) (best : f ∈ minimizers G c)
    (pos : 0 < edgeLength f e) :
    siteDist (natural t) (f.val v) < 2 := by
  have down := equality_at t joins.symm cross.down f best
  have top := (zeroComponent_constant G c inside f best).symm.trans (center f best)
  rw [top,center_cost] at down
  omega

/-- A center in this particular maximizing edge pin identifies the
destination of every same-color crossing on the arm. -/
theorem centerBank_of_crossing (hn : 0<n) (hm : 0<m) {c : Fin G.nE → Nat} {b e u v s t}
    (S : Finset (Fin G.nV)) (fallback : Terminal n m) (bit : Bool)
    (cross : Crossing c b e u v s t) (joins : G.Joins e u v) (inside : u∈S) (outside : v∉S)
    (armColor : actualColor G v bit=b) (live : 0<c e) (center : (pin hn hm c e).val u=.center) :
    centerBank (pin hn hm c e) S fallback e bit=t := by
  obtain ⟨best,pos⟩ := pin_spec hn hm c e live cross.priced
  have down := equality_at t joins.symm cross.down _ best
  rw [center,center_cost] at down
  unfold centerBank
  simp only [gates_of_crossing S joins inside outside,color_eq,armColor]
  exact nearest_of fallback b cross.destinationColor (by omega)

private theorem midpoint_cross {c : Fin G.nE → Nat} {b e u v s t} (a : Fin n) (d : Fin m)
    (cross : Crossing c b e u v s t) (joins : G.Joins e u v)
    (realized : ∃ g ∈ minimizers G c, g.val u=.midpoint a d) (f : Pinned G)
    (best : f∈minimizers G c) (pos : 0 < edgeLength f e) :
    (siteDist (natural (owner b a d)) (f.val v) < siteDist (natural (owner b a d)) (f.val u)) ↔
      towardOwner c (owner b a d) u v := by
  obtain ⟨g,hg,mid⟩ := realized
  have owned := cross.midpoint_owner g hg mid
  rw [cross.towardOwner_iff owned]
  rcases owned with hs|ht
  · rw [hs]
    have up := equality_at s joins cross.up f best
    exact iff_of_false (by omega) cross.different
  · rw [ht]
    have down := equality_at t joins.symm cross.down f best
    exact iff_of_true (by omega) rfl

/-- On each active center stub the numerical root is exactly the one in
the abstract local graph. This includes copied ordinary sleeves. -/
theorem centerBank_eq (B : Instance n m) (hn : 0<n) (hm : 0<m) {base}
    (arm : Arm B.G (zeroComponent B.G B.c base)) (fallback : Terminal n m)
    (center : ∀ f ∈ minimizers B.G B.c, f.val base=.center) :
    centerBank (pin hn hm B.c arm.edge) (zeroComponent B.G B.c base) fallback arm.edge arm.bit =
      centerLabel B.c (zeroComponent B.G B.c base) fallback arm.edge arm.bit := by
  let dual := pinned_minmax B.G hn hm
  rcases portWitness B dual arm with ⟨s,t,cross⟩|⟨a,d,pure,_⟩
  · obtain ⟨best,pos⟩ := pin_spec hn hm B.c arm.edge (by rw [B.one];decide) cross.priced
    have eq := center_label_at B.c _ fallback arm.joins arm.gate.property arm.exterior arm.blue
      arm.bit rfl (center_port_decode center arm.gate.property cross)
    rw [eq]
    unfold centerBank
    simp only [gates_of_crossing _ arm.joins arm.gate.property arm.exterior,color_eq]
    exact nearest_of fallback arm.blue cross.destinationColor
      (center_cross cross arm.joins center arm.gate.property _ best pos)
  · exact (center_not_cross B.c dual center pure).elim

/-- The owner comparison uses a single pin for the named edge, including
a private owner arm of a pure midpoint. -/
theorem midpointBank_eq (B : Instance n m) (hn : 0<n) (hm : 0<m) {base}
    (arm : Arm B.G (zeroComponent B.G B.c base)) (a : Fin n) (d : Fin m)
    (realized : ∃ f∈minimizers B.G B.c, f.val base=.midpoint a d) :
    midpointBank (pin hn hm B.c arm.edge) (zeroComponent B.G B.c base) a d arm.edge arm.bit =
      pooledLabel B.c (zeroComponent B.G B.c base) a d arm.edge arm.bit := by
  let dual := pinned_minmax B.G hn hm
  let f := pin hn hm B.c arm.edge
  have priced := boundary_positive B.c dual arm.joins arm.gate.property arm.exterior
    (fun g hg => B.core g hg _ (zeroComponent_ordinary B.G B.c arm.gate.property))
  obtain ⟨best,pos⟩ := pin_spec hn hm B.c arm.edge (by rw [B.one];decide) priced
  obtain ⟨g,hg,mid⟩ := realized
  rw [pooled_label_at B.c _ a d arm.joins arm.gate.property arm.exterior arm.blue arm.bit rfl]
  unfold midpointBank
  simp only [gates_of_crossing _ arm.joins arm.gate.property arm.exterior,color_eq]
  apply congrArg (bankTerminal arm.blue)
  congr 1
  apply propext
  rcases portWitness B dual arm with ⟨s,t,cross⟩|⟨i,j,pure,ends⟩
  · exact midpoint_cross a d cross arm.joins ⟨g,hg,
      (zeroComponent_constant B.G B.c arm.gate.property g hg).symm.trans mid⟩ _ best pos
  · obtain ⟨rfl,rfl⟩ := Site.midpoint.inj (mid.symm.trans (pure g hg))
    have atGate := fun z hz => (zeroComponent_constant B.G B.c arm.gate.property z hz).symm.trans (pure z hz)
    have col : terminalBlue (owner arm.blue a d)=arm.blue := by cases arm.blue <;> rfl
    have good := (pure_terminal_bank B.c dual arm.blue a d atGate (owner arm.blue a d) col).mpr rfl
    change (siteDist (natural (owner arm.blue a d)) (f.val arm.outside) <
        siteDist (natural (owner arm.blue a d)) (f.val arm.gate)) ↔ _
    rw [ends, f.property, atGate f best]
    apply iff_of_true _ good
    cases arm.blue <;> simp [owner,siteDist,natural,leftPrice,rightPrice]

end Multiflow.DoubleClique.Island.Frozen.PortPrices
