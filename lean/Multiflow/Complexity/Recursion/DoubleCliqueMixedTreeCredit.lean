import Multiflow.Complexity.Recursion.DoubleCliqueBridgeTreeCredit
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenArchiveLoss

/-! Credit for a mixed execution of warm fork phases, component splits
and three-small/one-large bridge retries. The queue term is the number
of genuinely pending vertices supplied by the calling physical frontier. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeTreeCredit BridgeMassOrder ForkValueScan

def potential (K Q b pending : ℕ) := K*budget b+(Q*pending)*localPrice b

private theorem price_le {a b : ℕ} (h : a≤b) : localPrice a≤localPrice b :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : a+1≤b+1) 2)
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)

private theorem edit_credit {b t d : ℕ} (fits : t+d≤b) :
    budget t+d*localPrice b≤budget b := by
  let f := (b+1).sqrt+1
  have root := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega : t+1≤b+1)) 1
  have monotone := Nat.pow_le_pow_left (by omega : t+1≤b+1) 2
  have t3 : (t+1)^3≤(t+1)*(b+1)^2 := by
    simpa [pow_succ',Nat.mul_assoc] using Nat.mul_le_mul_left (t+1) monotone
  have room : t+1+d≤b+1 := by omega
  have p := Nat.mul_le_mul_right ((b+1)^2) room
  have bound : (t+1)^3+d*(b+1)^2≤(b+1)^3 := by nlinarith
  calc
    budget t+d*localPrice b≤(t+1)^3*f+d*((b+1)^2*f) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ root) _
    _ = ((t+1)^3+d*(b+1)^2)*f := by ring
    _ ≤ budget b := Nat.mul_le_mul_right f bound

private theorem separate_credit {a b s : ℕ} (pa : 0<a) (pb : 0<b) (fits : a+b≤s) :
    budget a+budget b≤budget s := by
  let f := (s+1).sqrt+1
  have root (i : ℕ) (h : i≤s) : (i+1).sqrt+1≤f := Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1
  have cubic : (a+1)^3+(b+1)^3≤(s+1)^3 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤a from pa)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤b from pb)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le fits
    ring_nf;omega
  calc
    budget a+budget b ≤ (a+1)^3*f+(b+1)^3*f :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (root _ (by omega))) (Nat.mul_le_mul_left _ (root _ (by omega)))
    _ = ((a+1)^3+(b+1)^3)*f := by ring
    _ ≤ budget s := Nat.mul_le_mul_right f cubic

/-- A receipt measures arithmetic operations (the last index), including
the recursive calls. Its middle index is the incoming physical fork
queue length. Q is the common price multiplier for one pending vertex. -/
inductive Receipt (K Q : ℕ) : ℕ→ℕ→ℕ→Prop
  | leaf {b q w} (paid : w≤K*budget b) : Receipt K Q b q w
  | probe {b q localOps w} (paid : localOps≤Q*localPrice b) (rest : Receipt K Q b q w) :
      Receipt K Q b (q+1) (localOps+w)
  | edit {b t d q extra localOps w} (size : t+d≤b)
      (paid : localOps+(Q*extra)*localPrice b≤(K*d)*localPrice b)
      (next : Receipt K Q t (q+extra) w) : Receipt K Q b q (localOps+w)
  | advance {b t d q rem localOps w} (size : t+d≤b)
      (paid : localOps+(Q*rem)*localPrice b≤(K*d+Q*q)*localPrice b)
      (next : Receipt K Q t rem w) : Receipt K Q b q (localOps+w)
  | separate {b s t l r q w z} (leftPositive : 0<s) (rightPositive : 0<t) (size : s+t≤b)
      (queues : l+r≤q) (left : Receipt K Q s l w) (right : Receipt K Q t r z) :
      Receipt K Q b q (w+z)
  | bridge {b s t q f q₁ q₂ q₃ qt localOps w₁ w₂ w₃ wr} (small : s≤t) (lost : s+t<b)
      (inherit : qt≤q+f)
      (paid : localOps+(Q*(q₁+q₂+q₃+f))*localPrice b≤(K*(s+1))*localPrice b)
      (one : Receipt K Q s q₁ w₁) (two : Receipt K Q s q₂ w₂) (three : Receipt K Q s q₃ w₃)
      (large : Receipt K Q t qt wr) : Receipt K Q b q (localOps+w₁+w₂+w₃+wr)

/-- The large child is charged only for new queue entries. Its inherited
queue stays on the same branch and is never allocated to a small retry. -/
theorem bound {K Q b q w : ℕ} (path : Receipt K Q b q w) : w≤potential K Q b q := by
  induction path with
  | leaf paid => exact paid.trans (Nat.le_add_right _ _)
  | @probe b q localOps w paid _ ih =>
    unfold potential at *
    have eq : Q*(q+1)*localPrice b=Q*q*localPrice b+Q*localPrice b := by ring
    omega
  | @edit b t d q f ops w fits paid _ ih =>
    let p := localPrice b
    have dp := Nat.mul_le_mul_left K (edit_credit fits)
    have keep := Nat.mul_le_mul_left (Q*(q+f)) (price_le (show t≤b by omega))
    unfold potential at *
    nlinarith only [dp,keep,paid,ih]
  | @advance b t d q rem ops w fits paid _ ih =>
    have drop := Nat.mul_le_mul_left K (edit_credit fits)
    have carry := Nat.mul_le_mul_left (Q*rem) (price_le (show t≤b by omega))
    unfold potential at *
    nlinarith only [drop,carry,paid,ih]
  | @separate b s t l r q w z lp rp fits queues _ _ hl hr =>
    have dp := Nat.mul_le_mul_left K (separate_credit lp rp fits)
    have lprice := Nat.mul_le_mul_left (Q*l) (price_le (show s≤b by omega))
    have rprice := Nat.mul_le_mul_left (Q*r) (price_le (show t≤b by omega))
    have both := Nat.mul_le_mul_right (localPrice b) (Nat.mul_le_mul_left Q queues)
    unfold potential at *
    nlinarith only [dp,lprice,rprice,both,hl,hr]
  | @bridge b s t q f q₁ q₂ q₃ qt ops w₁ w₂ w₃ wr small lost inherit paid _ _ _ _ h₁ h₂ h₃ h₄ =>
    have surplus := Nat.mul_le_mul_left K (step_weighted small lost)
    have sp := price_le (show s≤b by omega)
    have tp := price_le (show t≤b by omega)
    have A := Nat.mul_le_mul_left (Q*q₁) sp
    have B := Nat.mul_le_mul_left (Q*q₂) sp
    have C := Nat.mul_le_mul_left (Q*q₃) sp
    have D := Nat.mul_le_mul (Nat.mul_le_mul_left Q inherit) tp
    unfold potential at *
    nlinarith only [surplus,A,B,C,D,paid,h₁,h₂,h₃,h₄]

/-- Inactive components can be billed on the parent-sized graph. Each
unit of their removed score pays a parent-price query, including probes
that retire mixed slots found in those terminal components. -/
theorem terminal_share {K Q b t inactive q ops w : ℕ} (fits : t+inactive≤b)
    (localFee : ops≤(K*inactive)*localPrice b) (rest : Receipt K Q t q w) :
    Receipt K Q b q (ops+w) :=
  Receipt.edit (extra:=0) fits (by simpa using localFee) (by simpa using rest)

theorem initial {K Q b q w : ℕ} (path : Receipt K Q b q w) (fresh : Q*q≤K*(b+1)) :
    w≤2*K*budget b := by
  have h := bound path
  have stored := Nat.mul_le_mul_right (localPrice b) fresh
  have eq : (b+1)*localPrice b=budget b := by unfold localPrice budget;ring
  unfold potential at h
  have fare : Q*q*localPrice b≤K*budget b := stored.trans_eq ((Nat.mul_assoc _ _ _).trans (congrArg (K*·) eq))
  nlinarith only [h,fare]

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

/-- Exact changes of the physical bridge score at old-numbered forks
and passed color edits give the credits consumed by the edit constructor. -/
theorem fork_score {v} (P : FourFork G c v) :
    score (queryGraph P) (queryCapacity P)+2+2*ForkTagPotential.ordinaryPairs P=score G c := by
  have delta := ForkPhaseSchedule.size_split P
  change 1+G.nV+(G.nE+2)+2*(∑e,queryCapacity P e)+2=1+G.nV+G.nE+2*(∑e,c e) at delta
  have mass := ForkTagPotential.split_mass P
  rw [ForkTagPotential.mass_eq,ForkTagPotential.mass_eq] at mass
  unfold score;omega

theorem tag_score (e : Fin G.nE) (one : c e=1) (ord : IsOrdinaryEdge G e)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) :
    score (tagNetwork e red blue) (cornerCapacity c e r)+1=score G c := by
  have cap := ForkTagPotential.tag_capacity (c:=c) e r
  have mass := corner_ordinary_mass c e ord red blue r
  rw [one] at cap mass
  change 2*ordinaryMass (tagNetwork e red blue) (cornerCapacity c e r)+(∑j : Fin (G.nE+4),cornerCapacity c e r j)+1=2*ordinaryMass G c+∑j,c j
  omega

/-- The operation-level inputs of the fork resumption carry *the supplied
queue* and the proof for every omitted vertex. This never constructs a
fresh full list when continuing onto a large shore. -/
structure Frontier (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) where
  queue : List (Fin G.nV)
  preserved : PersistentForkLoop.Cached (PureTagResume.prices hn hm) G c queue

end Multiflow.DoubleClique.Island.MixedTreeCredit
