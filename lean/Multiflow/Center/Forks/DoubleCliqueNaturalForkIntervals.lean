import Multiflow.Center.Forks.DoubleCliqueNaturalForkCritical

/-! The two possible directed terminal-interval types on a unit
restoring link at a naturally labeled fork. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open SitePrice (meet)
variable {n m : ℕ}

def LinkInterval (x y : Site n m) (a b : Terminal n m) : Prop :=
  siteDist (natural a) x + siteDist x y + siteDist y (natural b) = 2*dist a b

private theorem center_leg (s a b : Terminal n m)
    (path : LinkInterval (natural s) .center a b) : a=s ∧ dist s b=2 := by
  have two (t : Terminal n m) : siteDist (natural t) .center=2 := by cases t <;> rfl
  have maxD : dist a b≤2 := by cases a <;> cases b <;> simp [dist] <;> split <;> decide
  simp only [LinkInterval,two,siteDist_symm .center (natural b)] at path
  have zero : natural a = natural s := (siteDist_eq_zero _ _).mp (by omega)
  have eq : a=s := by cases a <;> cases s <;> simp_all [natural]
  exact ⟨eq,by rw [←eq]; omega⟩

private theorem reverse_path {x y : Site n m} {a b : Terminal n m}
    (p : LinkInterval x y a b) : LinkInterval y x b a := by
  have r : dist a b = dist b a := by cases a <;> cases b <;> simp [dist,eq_comm]
  simpa only [LinkInterval,siteDist_symm (natural b) y,siteDist_symm y x,
    siteDist_symm x (natural a),← r,add_comm,add_assoc,add_left_comm] using p

private theorem midpoint_name (s : Terminal n m) (x : Site n m)
    (one : siteDist (natural s) x=1) :
    ∃ u : Terminal n m, dist s u=1 ∧ x=meet (natural s) (natural u) := by
  cases s with
  | inl a =>
    cases x with
    | midpoint i j =>
      have own : a=i := by simpa [natural,siteDist,leftPrice] using one
      subst i
      exact ⟨.inr j,rfl,rfl⟩
    | _ => simp [natural,siteDist,leftPrice] at one <;> split_ifs at one <;> contradiction
  | inr b =>
    cases x with
    | midpoint i j =>
      have own : b=j := by simpa [natural,siteDist,rightPrice] using one
      subst j
      exact ⟨.inl i,rfl,rfl⟩
    | _ => simp [natural,siteDist,rightPrice] at one <;> split_ifs at one <;> contradiction

private theorem ends (s t p : Terminal n m) (cross : dist s t=1)
    (one : siteDist (natural p) (meet (natural s) (natural t))=1) : p=s ∨ p=t := by
  cases s <;> cases t <;> cases p <;>
    simp_all [natural,meet,siteDist,leftPrice,rightPrice,dist] <;> split_ifs at * <;> simp_all

private theorem dist_comm (s t : Terminal n m) : dist s t=dist t s := by
  cases s <;> cases t <;> simp [dist,eq_comm]

private theorem midpoint_orientation (s u v a b : Terminal n m) (x y : Site n m)
    (ux : dist s u=1) (vy : dist s v=1) (xnear : siteDist (natural s) x=1)
    (ynear : siteDist (natural s) y=1) (xmid : x=meet (natural s) (natural u))
    (ymid : y=meet (natural s) (natural v)) (apart : siteDist x y=2)
    (path : LinkInterval x y a b) : a=u ∧ b=v := by
  have tail (t : Terminal n m) (p : Site n m) (near : siteDist (natural s) p=1) :
      0 < siteDist (natural t) p := by
    apply Nat.pos_of_ne_zero
    intro zero
    have eq := (siteDist_eq_zero _ _).mp zero
    rw [← eq,natural_distance] at near
    omega
  have maxD : dist a b≤2 := by cases a <;> cases b <;> simp [dist] <;> split <;> decide
  have total := path
  change siteDist (natural a) x + siteDist x y + siteDist y (natural b) = _ at total
  rw [siteDist_symm y (natural b),apart] at total
  have first : siteDist (natural a) x=1 := by have := tail a x xnear; have := tail b y ynear; omega
  have last : siteDist (natural b) y=1 := by have := tail a x xnear; have := tail b y ynear; omega
  have both : dist a b=2 := by omega
  obtain h|h := ends s u a ux (xmid ▸ first)
  · subst a
    obtain k|k := ends s v b vy (ymid ▸ last)
    · subst b; cases s <;> simp [dist] at both
    · subst b; omega
  · obtain k|k := ends s v b vy (ymid ▸ last)
    · subst b
      rw [h,dist_comm] at both
      omega
    · exact ⟨h,k⟩

/-- A directed root-to-center link fixes its first terminal; the reverse
link fixes the last. A pair of different midpoints fixes both terminals. -/
theorem unit_interval_cases (s : Terminal n m) (x y : Site n m) (hx : InLink s x)
    (hy : InLink s y) (apart : siteDist x y=2) :
    (x=natural s ∧ y=.center ∧ ∀ a b, LinkInterval x y a b → a=s ∧ dist s b=2) ∨
    (x=.center ∧ y=natural s ∧ ∀ a b, LinkInterval x y a b → b=s ∧ dist s a=2) ∨
    ∃ u v : Terminal n m, u≠v ∧ dist s u=1 ∧ dist s v=1 ∧
      x=meet (natural s) (natural u) ∧ y=meet (natural s) (natural v) ∧
      ∀ a b, LinkInterval x y a b → a=u ∧ b=v := by
  have dself (z : Site n m) := (siteDist_eq_zero z z).mpr rfl
  have center (p : Site n m) (near : siteDist (natural s) p=1) : siteDist .center p=1 := by
    cases s <;> cases p <;> simp [siteDist,natural,leftPrice,rightPrice] at * <;>
      split_ifs at * <;> simp_all
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · rw [dself] at apart; contradiction
  · exact Or.inl ⟨rfl,rfl,center_leg s⟩
  · omega
  · exact Or.inr (Or.inl ⟨rfl,rfl,fun _ _ h => center_leg s _ _ (reverse_path h)⟩)
  · contradiction
  · rw [center _ hy] at apart; contradiction
  · rw [siteDist_symm] at apart; omega
  · rw [siteDist_symm,center _ hx] at apart; contradiction
  · obtain ⟨u,ux,xmid⟩ := midpoint_name s x hx
    obtain ⟨v,vy,ymid⟩ := midpoint_name s y hy
    have ne : u≠v := by rintro rfl; rw [xmid,ymid,dself] at apart; contradiction
    exact Or.inr (Or.inr ⟨u,v,ne,ux,vy,xmid,ymid,fun a b =>
      midpoint_orientation s u v a b x y ux vy hx hy xmid ymid apart⟩)

end Multiflow.DoubleClique.Island.NaturalFork
