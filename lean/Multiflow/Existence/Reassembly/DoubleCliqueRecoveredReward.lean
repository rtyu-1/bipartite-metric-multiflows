import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport
import Multiflow.Algorithm.PathRecovery.DoubleCliqueTagRecovery
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagRewards

/-! Determine the terminal reward after pairing two tagged paths across
the restored physical sleeve, including midpoint labels sharing one owner. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

theorem tagColorLoad_pos_iff (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (e : Fin G.nE) (isBlue : Route G → Bool) (b : Bool) :
    0 < tagColorLoad F e isBlue b ↔
      ∃ z ∈ F, 0 < z.2 ∧ z.1.uses e = true ∧ isBlue z.1 = b := by
  induction F with
  | nil => simp [tagColorLoad]; rfl
  | cons z F ih =>
    have nt := fun w hw => nn w (List.mem_cons_of_mem _ hw)
    have tn := tagColorLoad_nonneg F nt e isBlue b
    have zn := nn z List.mem_cons_self
    have split : tagColorLoad (z :: F) e isBlue b =
        (if z.1.uses e = true ∧ isBlue z.1 = b then 1 else 0) * z.2 +
        tagColorLoad F e isBlue b := rfl
    rw [split,List.exists_mem_cons_iff,← ih nt]
    by_cases h : z.1.uses e = true ∧ isBlue z.1 = b
    · simp only [h,if_true,one_mul,and_true]
      constructor
      · intro hs
        by_cases pos : 0 < z.2
        · exact Or.inl pos
        · exact Or.inr (by linarith)
      · rintro (h|h) <;> linarith
    · simp [h]

def midpointOwner (isBlue : Bool) (a : Fin n) (b : Fin m) : Terminal n m :=
  if isBlue then .inr b else .inl a

private theorem dist_comm (s t : Terminal n m) : dist s t = dist t s := by
  cases s <;> cases t <;> simp [dist,eq_comm]

set_option maxHeartbeats 800000 in
private theorem interval_owners (a d : Fin n) (b k : Fin m) (different : ¬(a = d ∧ b = k))
    (s t : Terminal n m)
    (geod : siteDist (natural s) (.midpoint a b) + siteDist (.midpoint a b) (.midpoint d k) +
      siteDist (.midpoint d k) (natural t) = siteDist (natural s) (natural t)) :
    dist (midpointOwner (terminalBlue s) a b) (midpointOwner (terminalBlue s) d k) = 2 := by
  cases s <;> cases t <;>
    simp_all [terminalBlue,midpointOwner,siteDist,leftPrice,rightPrice,natural,dist] <;>
    split_ifs at * <;> simp_all

/-- Positive traffic of a color on a tight midpoint-to-midpoint edge
forces distinct owners of that color, even when the two midpoint labels
share their owner in the other color. -/
theorem positive_midpoint_owner_distance (c : Fin G.nE → ℕ) (F : Stock G)
    (feas : Feasible G c F) (e : Fin G.nE) (f : Pinned G) (tight : value F = pinnedCost c f)
    (a d : Fin n) (b k : Fin m) (left : f.val (G.edge e).1 = .midpoint a b)
    (right : f.val (G.edge e).2 = .midpoint d k) (different : ¬(a = d ∧ b = k))
    (color : Bool) (traffic : 0 < tagColorLoad F e (fun p => terminalBlue p.src) color) :
    dist (midpointOwner color a b) (midpointOwner color d k) = 2 := by
  obtain ⟨⟨p,w⟩,mem,pos,used,root⟩ := (tagColorLoad_pos_iff F feas.1 e _ color).mp traffic
  obtain ⟨pre,post,u,v,cut,first,join,last⟩ :=
    factor_used_edge p.steps p.walksTo (List.contains_iff_mem.mp used)
  have eq := (geodesic_piece_of_positive_route f.val f.property feas tight mem pos
    pre [(e,v)] post (by simpa using cut) first (show G.WalksTo u [(e,v)] v from ⟨join,rfl⟩) last).2
  change terminalBlue p.src = color at root
  rw [← root]
  rcases join with h|h
  · simp only [h] at left right
    rw [left,right] at eq
    exact interval_owners a d b k different p.src p.dst eq
  · simp only [h] at left right
    rw [left,right] at eq
    rw [dist_comm]
    exact interval_owners d a k b (fun ⟨he,hk⟩ => different ⟨he.symm,hk.symm⟩) p.src p.dst eq

private theorem distance_of_ends {H : Network n m} {p : Route H} {tag other : Terminal n m}
    (ends : TagEnds p tag other) (score : dist tag other = 2) : dist p.src p.dst = 2 := by
  rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> rw [hs,hd]
  · rw [dist_comm,score]
  · exact score

/-- Between two midpoint banks a color can be restored exactly when its two
owners differ. At a center--midpoint bank both colors are available. -/
def TagColorAllowed (color : Bool) : Site n m → Site n m → Prop
  | .midpoint a b, .midpoint d k =>
    dist (midpointOwner color a b) (midpointOwner color d k) = 2
  | _, _ => True

theorem tagColorAllowed_of_traffic (c : Fin G.nE → ℕ) (F : Stock G) (feas : Feasible G c F)
    (e : Fin G.nE) (f : Pinned G) (tight : value F = pinnedCost c f)
    {red : Bool → Fin n} {blue : Bool → Fin m}
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (color : Bool) (traffic : 0 < tagColorLoad F e (fun p => terminalBlue p.src) color) :
    TagColorAllowed color (f.val (G.edge e).1) (f.val (G.edge e).2) := by
  generalize hl : f.val (G.edge e).1 = L at banks ⊢
  generalize hh : f.val (G.edge e).2 = R at banks ⊢
  cases banks with
  | centerLeft => trivial
  | centerRight => trivial
  | twoMidpoints a d b k diff _ _ _ _ =>
    exact positive_midpoint_owner_distance c F feas e f tight a d b k hl hh diff color traffic

/-- Sewing at a legal color uses the two gate labels and the child stock.
The original optimum need not have used this color. -/
theorem recovered_pair_reward_of_allowed (e : Fin G.nE) (f : Pinned G)
    (red : Bool → Fin n) (blue : Bool → Fin m)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (color : Bool) (allowed : TagColorAllowed color (f.val (G.edge e).1) (f.val (G.edge e).2))
    {C : Fin (G.nE+4) → ℕ} {S : Stock (tagNetwork e red blue)}
    (valid : Feasible _ C S) (equal : value S = pinnedCost C (tagPin e red blue f))
    (p : Bool → Route (tagNetwork e red blue)) (mass : Bool → ℝ)
    (mem : ∀ g, (p g,mass g) ∈ S) (pos : ∀ g, 0 < mass g)
    (used : ∀ g, (p g).uses ((tagIndex g color).natAdd G.nE) = true)
    (other : Bool → Terminal n m) (ends : ∀ g, TagEnds (p g) (tagRoot red blue g color) (other g)) :
    dist (other false) (other true) = 2 ∧
      dist (p false).src (p false).dst + dist (p true).src (p true).dst =
        dist (other false) (other true) + 2 := by
  have mid (g : Bool) (a : Fin n) (b : Fin m)
      (h : f.val (gateVertex e g) = .midpoint a b) (hr : red g ≠ a) (hb : blue g ≠ b) :
      other g = midpointOwner color a b ∧ dist (p g).src (p g).dst = 2 := by
    have owner := restored_midpoint_owner (p g) g color a b (tagPin e red blue f)
      h hr hb valid equal (mem g) (pos g) (used g) (ends g)
    refine ⟨owner,distance_of_ends (ends g) ?_⟩
    rw [owner]
    cases color <;> simp [tagRoot,dist,hr,hb]
  have center (g : Bool) (h : f.val (gateVertex e g) = .center) :
      dist (tagRoot red blue g color) (other g) = 2 ∧ dist (p g).src (p g).dst = 2 := by
    have score := restored_center_distance (p g) g color (tagPin e red blue f) h
      valid equal (mem g) (pos g) (used g) (ends g)
    exact ⟨score,distance_of_ends (ends g) score⟩
  generalize hl : f.val (G.edge e).1 = L at banks
  generalize hh : f.val (G.edge e).2 = R at banks
  cases banks with
  | centerLeft a b ra bb rn bn =>
    obtain ⟨cl,p0⟩ := center false hl
    obtain ⟨mr,p1⟩ := mid true a b hh rn bn
    have tag : tagRoot red blue false color = midpointOwner color a b := by
      cases color <;> simp [tagRoot,midpointOwner,ra,bb]
    have s : dist (other false) (other true) = 2 := by rw [mr,← tag,dist_comm,cl]
    exact ⟨s,by rw [p0,p1,s]⟩
  | centerRight a b ra bb rn bn =>
    obtain ⟨ml,p0⟩ := mid false a b hl rn bn
    obtain ⟨cr,p1⟩ := center true hh
    have tag : tagRoot red blue true color = midpointOwner color a b := by
      cases color <;> simp [tagRoot,midpointOwner,ra,bb]
    have s : dist (other false) (other true) = 2 := by rw [ml,← tag,cr]
    exact ⟨s,by rw [p0,p1,s]⟩
  | twoMidpoints a d b k diff ar dr br kr =>
    obtain ⟨ml,p0⟩ := mid false a b hl ar br
    obtain ⟨mr,p1⟩ := mid true d k hh dr kr
    have s : dist (other false) (other true) = 2 := by
      rw [ml,mr]
      simpa only [hl,hh,TagColorAllowed] using allowed
    exact ⟨s,by rw [p0,p1,s]⟩

/-- Every physical pair at a positive-traffic corner recovers two distinct
terminals of the same color. Each tagged child has reward two, and
restoring the sleeve subtracts exactly two from their combined reward. -/
theorem recovered_pair_reward (c : Fin G.nE → ℕ) (F : Stock G) (feas : Feasible G c F)
    (e : Fin G.nE) (f : Pinned G) (tight : value F = pinnedCost c f)
    (red : Bool → Fin n) (blue : Bool → Fin m)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (color : Bool) (traffic : 0 < tagColorLoad F e (fun p => terminalBlue p.src) color)
    {C : Fin (G.nE+4) → ℕ} {S : Stock (tagNetwork e red blue)}
    (valid : Feasible _ C S) (equal : value S = pinnedCost C (tagPin e red blue f))
    (p : Bool → Route (tagNetwork e red blue)) (mass : Bool → ℝ)
    (mem : ∀ g, (p g,mass g) ∈ S) (pos : ∀ g, 0 < mass g)
    (used : ∀ g, (p g).uses ((tagIndex g color).natAdd G.nE) = true)
    (other : Bool → Terminal n m) (ends : ∀ g, TagEnds (p g) (tagRoot red blue g color) (other g)) :
    dist (other false) (other true) = 2 ∧
      dist (p false).src (p false).dst + dist (p true).src (p true).dst =
        dist (other false) (other true) + 2 :=
  recovered_pair_reward_of_allowed e f red blue banks color
    (tagColorAllowed_of_traffic c F feas e f tight banks color traffic)
    valid equal p mass mem pos used other ends

/-- Sum the recovery identity over paired copies with their physical
weights. A full unit sleeve has total pairing weight one and drops exactly
two units of tagged reward, independently of how the two banks were matched. -/
theorem recovered_family_reward {I : Type*} [Fintype I] {H : Network n m}
    (p : I → Bool → Route H) (other : I → Bool → Terminal n m) (w : I → ℝ)
    (pairs : ∀ i, dist ((p i false).src) ((p i false).dst) +
      dist ((p i true).src) ((p i true).dst) = dist (other i false) (other i true) + 2) :
    (∑ i, (dist (p i false).src (p i false).dst : ℝ) * w i) +
      (∑ i, (dist (p i true).src (p i true).dst : ℝ) * w i) =
    (∑ i, (dist (other i false) (other i true) : ℝ) * w i) + 2 * ∑ i, w i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, ← add_mul]
  apply congrArg (· * w i)
  exact_mod_cast pairs i

end Multiflow.DoubleClique.Island

