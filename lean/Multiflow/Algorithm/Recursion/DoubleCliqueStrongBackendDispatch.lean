import Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Supply capacity-independent original-edge certificates to recursive
callers which quantify over all terminal part sizes. -/
namespace Multiflow.DoubleClique.StrongBackendDispatch
open Island Island.EdgePriceQuery
open private pull pull_ok projectRecord from Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend
variable {n m p q : ℕ} {G : Network n m}

private theorem unrotate {v : ℕ} (i : Fin v) :
    (finRotate (v+1)).symm i.succ = i.castSucc :=
  (finRotate (v+1)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm

/-- Append the isolated vertex behind every original vertex ID. -/
private def appendTerminal (G : Network n m) : Padding G (n+1) m where
  size := G.nV+1
  vertex := Fin.castSuccEmb
  tag := (addLeft G).tag
  site := (addLeft G).site.trans (finRotate (G.nV+1)).symm.toEmbedding
  commute := by
    intro t
    change (finRotate _).symm ((addLeft G).site ((addLeft G).tag t)) = (G.terminal t).castSucc
    rw [(addLeft G).commute]
    exact unrotate _
  oldSite := by
    intro t v eq
    apply (addLeft G).oldSite t v
    change (finRotate _).symm ((addLeft G).site t) = v.castSucc at eq
    rw [←unrotate v] at eq
    exact (finRotate _).symm.injective eq
  metric := (addLeft G).metric

/-- Raw records already carry the original vertex and edge IDs. -/
private def unchanged (D : Padding G p q) (c : Fin G.nE → ℕ) (v :
    ∀ i, (D.vertex i).val = i.val) (a : Answer D.network) (checked : a.check c=true) :
    {ans : Answer G // ans.check c=true} := by
  let out : Answer G := ⟨a.doubled,a.pathDen,a.paths,a.dualDen,a.lengths⟩
  have ok := pull_ok D id v c a checked
  have same : pull D id a = out := by
    have proj : projectRecord id = id := by funext r; cases r; rfl
    simp [pull,out,proj]
  exact ⟨out,same ▸ ok⟩

def allowance (s : ℕ) :=
  161000000000000000000*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^6

private theorem allowance_mono {s t : ℕ} (h : s≤t) : allowance s ≤ allowance t := by
  unfold allowance
  gcongr
  · exact Nat.sqrt_le_sqrt h
  · exact Nat.clog_mono_right 2 h

def budget (G : Network n m) := allowance (3+G.nV+G.nE)+16

private def direct (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (s : ℕ)
    (room : 1+G.nV+G.nE≤s) :
    AlgorithmArithmeticCG.BoundedWork {a : Answer G // a.check c=true} (allowance s + 16) := by
  let run := StrongOriginalBackend.solveCertified hn hm c
  have bill := (StrongOriginalBackend.solve_work hn hm c).2
  exact ⟨⟨run.answer,run.checked⟩,run.ops+16,
    Nat.add_le_add_right (bill.trans (allowance_mono room)) 16⟩

/-- Two appended isolated vertices give a positive arity at both ends. The
same raw answer lists can be reused at each of the three transports. -/
private def padded (G : Network n m) (c : Fin G.nE → ℕ) :
    AlgorithmArithmeticCG.BoundedWork {a : Answer G // a.check c=true} (budget G) := by
  let left := appendTerminal G
  let sw := swapParts left.network
  let right := appendTerminal sw.network
  let run := direct (G := right.network) (Nat.zero_lt_succ m) (Nat.zero_lt_succ n) c
    (3+G.nV+G.nE) (by change 1+(G.nV+1+1)+G.nE ≤ _; omega)
  let a₁ := unchanged right c (fun _ => rfl) run.value.val run.value.property
  let a₂ := unchanged sw c (fun _ => rfl) a₁.val a₁.property
  let a := unchanged left c (fun _ => rfl) a₂.val a₂.property
  exact ⟨a,run.ops,run.ops_le⟩

def certified (G : Network n m) (c : Fin G.nE → ℕ) :
    AlgorithmArithmeticCG.BoundedWork {a : Answer G // a.check c=true} (budget G) :=
  if h : 0<n ∧ 0<m then direct h.1 h.2 c (3+G.nV+G.nE) (by omega)
  else padded G c

def solve (G : Network n m) (c : Fin G.nE → ℕ) : Answer G := (certified G c).value.val

theorem checked (G : Network n m) (c : Fin G.nE → ℕ) : (solve G c).check c=true :=
  (certified G c).value.property

theorem positive (G : Network n m) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    solve G c = (StrongOriginalBackend.solveCertified hn hm c).answer := by
  simp only [solve,certified,dif_pos (And.intro hn hm),direct]

theorem solve_work (G : Network n m) (c : Fin G.nE → ℕ) :
    let s := 3+G.nV+G.nE
    (certified G c).ops ≤ 161000000000000000000*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^6+16 :=
  (certified G c).ops_le

end Multiflow.DoubleClique.StrongBackendDispatch
