import Multiflow.Center.Matchings.DoubleCliqueCenterProgressReceiver

/-! The price bound at a receiver of two sharp active ports, obtained
by the height argument on the common exterior. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
variable {n m : ℕ}
variable {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} {E : FourFork B.G B.c w} {t : Terminal n m}

/-- A receiver with two active ports cannot pay the transported upper
bound, for any labels at its two remaining neighbors. -/
theorem SingleArm.aab_active_receiver_floor (T : SingleArm E t) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (s b : Terminal n m)
    (ts : dist t s=2) (tb : dist t b=1) (h p q : Fin 3) (hp : h≠p) (hq : h≠q) (pq : p≠q)
    (ph : T.price (barrierRow t s h) = -2) (pp : T.price (barrierRow t s p) = -2)
    (U : Row n m) (shared : U h=natural s) :
    -2 - (siteDist (natural b) (U p) : ℤ) - siteDist (natural b) (U q) < T.price U :=
  CenterProgress.Receiver.from_existing_two_corner T hn hm dual ts tb h p q hp hq pq ph pp U shared

end Karzanov.DoubleClique.Island.ExteriorPrice
