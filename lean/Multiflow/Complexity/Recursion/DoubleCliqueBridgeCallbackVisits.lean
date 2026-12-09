import Mathlib.Data.Erased
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSelectedCall
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichTagSchedule

/-! Physical callback arguments in the rich/sparse bridge scheduler. An
observer may assign a different counter to each gate test, terminal child,
and untagged rich solve. The same work-returning routines then identify all
callbacks via the exact increment in their observed charge. -/
namespace Multiflow.DoubleClique.Island.BridgeCallbackVisits
open AlgorithmArithmeticSparse (Work)
open BridgeRouting BridgeSew BridgePacketRead BridgeSparseProbe BridgeLargeTag
open BridgeCountSchedule (Outcome)
open private separated retryTag from Multiflow.Existence.Bridges.DoubleCliqueBridgeLargeTag
open private fresh from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
open private Covers absentColor from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBilateral
variable {n m : ℕ} {G : Network n m} {c a b : Fin G.nE→ℕ} {P Q : Tight n m}

/-- Sides refer to the small and large shores of the physical split. -/
inductive Call (n m : ℕ)
  | gate (large : Bool) (terminal : T n m)
  | child (large : Bool) (terminal : T n m)
  | rich (large : Bool)

/-- The ordinary execution and a delayed call log. Testing the log by an
arbitrary fee instruments each executed callback without changing its
returned data. The unobserved program only reads `actual`. -/
structure CallLog (n m : ℕ) {α : Type} (actual : Work α) where
  calls : List (Call n m)
  observed : (Call n m → ℕ) → Work α
  agrees : ∀ fee, (observed fee).value=actual.value ∧
    (observed fee).ops=actual.ops+(calls.map fee).sum

structure Receipt (n m : ℕ) (α : Type) where
  actual : Work α
  log : Erased (CallLog n m actual)

noncomputable abbrev Receipt.calls (r : Receipt n m α) := r.log.out.calls
noncomputable abbrev Receipt.observed (r : Receipt n m α) := r.log.out.observed
theorem Receipt.agrees (r : Receipt n m α) (fee : Call n m → ℕ) :
    (r.observed fee).value=r.actual.value ∧ (r.observed fee).ops=r.actual.ops+(r.calls.map fee).sum :=
  r.log.out.agrees fee

def Receipt.mapValue (r : Receipt n m α) (f : α → β) : Receipt n m β where
  actual := ⟨f r.actual.value,r.actual.ops⟩
  log := Erased.mk {
    calls := r.calls
    observed fee := ⟨f (r.observed fee).value,(r.observed fee).ops⟩
    agrees fee := ⟨congrArg f (r.agrees fee).1,(r.agrees fee).2⟩ }

/-- Attach a verified postcondition to both the ordinary answer and
every observation of that answer. -/
def Receipt.certify (r : Receipt n m α) (P : α → Prop) (ok : P r.actual.value) :
    Receipt n m {v // P v} where
  actual := ⟨⟨r.actual.value,ok⟩,r.actual.ops⟩
  log := Erased.mk {
    calls := r.calls
    observed fee := ⟨⟨(r.observed fee).value,(r.agrees fee).1.symm ▸ ok⟩,(r.observed fee).ops⟩
    agrees fee := ⟨Subtype.ext (r.agrees fee).1,(r.agrees fee).2⟩ }

/-- Restore the parent's output after the scheduling decision, and charge
the parent's own work independently of the callback observations. -/
def Receipt.restore (r : Receipt n m α) (f : α → β) (localCost : ℕ) : Receipt n m β where
  actual := ⟨f r.actual.value,localCost+r.actual.ops⟩
  log := Erased.mk {
    calls := r.calls
    observed fee := ⟨f (r.observed fee).value,localCost+(r.observed fee).ops⟩
    agrees fee := ⟨congrArg f (r.agrees fee).1,by
      change localCost+(r.observed fee).ops=_
      rw [(r.agrees fee).2,←Nat.add_assoc]⟩ }

/-- A leaf that returns without invoking a physical bridge callback. -/
def Receipt.quiet (work : Work α) : Receipt n m α where
  actual := work
  log := Erased.mk {
    calls := []
    observed _ := work
    agrees _ := by simp }

/-- Charge setup and the restoration of this very answer on the original
graph. An observer sees the same returned path table, so its restoration
charge is identical. -/
def Receipt.recover (r : Receipt n m α) (f : α → β) (before : ℕ) (after : α → ℕ) : Receipt n m β where
  actual := ⟨f r.actual.value,before+r.actual.ops+after r.actual.value⟩
  log := Erased.mk {
    calls := r.calls
    observed fee := ⟨f (r.observed fee).value,before+(r.observed fee).ops+after (r.observed fee).value⟩
    agrees fee := ⟨congrArg f (r.agrees fee).1,by
      change before+(r.observed fee).ops+after (r.observed fee).value=_
      rw [(r.agrees fee).1,(r.agrees fee).2]
      change before+(r.actual.ops+_)+after r.actual.value=before+r.actual.ops+after r.actual.value+_
      omega⟩ }

@[simp] theorem Receipt.quiet_calls (w : Work α) : (Receipt.quiet (n:=n) (m:=m) w).calls=[] := by
  simp only [Receipt.calls,Receipt.quiet,Erased.out_mk]

@[simp] theorem Receipt.restore_calls (r : Receipt n m α) (f : α → β) (q : ℕ) :
    (r.restore f q).calls=r.calls := by
  simp only [Receipt.calls,Receipt.restore,Erased.out_mk]

@[simp] theorem Receipt.recover_calls (r : Receipt n m α) (f : α → β) (b : ℕ) (a : α → ℕ) :
    (r.recover f b a).calls=r.calls := by
  simp only [Receipt.calls,Receipt.recover,Erased.out_mk]

private def bump (x : Work α) (q : ℕ) : Work α := ⟨x.value,x.ops+q⟩

private def probeAt (large : Bool) (fee : Call n m → ℕ) (probe : ∀t,Probe (P t))
    (t : T n m) : Probe (P t) :=
  {probe t with ops:=(probe t).ops+fee (.gate large t)}

private theorem bump_value (x : Work α) (q : ℕ) : (bump x q).value=x.value := rfl
private theorem bump_ops (x : Work α) (q : ℕ) : (bump x q).ops=x.ops+q := rfl
private theorem probe_value (s : Bool) (fee : Call n m → ℕ) (probe : ∀t,Probe (P t)) (t) :
    (probeAt s fee probe t).value=(probe t).value := rfl
private theorem probe_ops (s : Bool) (fee : Call n m → ℕ) (probe : ∀t,Probe (P t)) (t) :
    (probeAt s fee probe t).ops=(probe t).ops+fee (.gate s t) := rfl

private def first (hn : 2≤n) (hm : 2≤m) (color : Bool) : T n m :=
  if color then .inl ⟨0,by omega⟩ else .inr ⟨0,by omega⟩

section
variable (hn : 2≤n) (hm : 2≤m) (e : Fin G.nE) (g : Bool) (ord : IsOrdinaryEdge G e)
local notation "x" => gateVertex (G:=G) e g
local notation "y" => gateVertex (G:=G) e (!g)

private theorem fresh_bump (sp : Sparse P) (probe : ∀t,Probe (P t))
    (side : Bool) (fee : Call n m → ℕ) (color : Bool) :
    fresh hn hm P sp (probeAt side fee probe) color =
      bump (fresh hn hm P sp probe color) (fee (.gate side (first hn hm color))) := rfl

/-- One rich large shore. The final call is either a recursive child at
the repeated root or the untagged solve on the large bank. -/
def largeRichCalls (sp : Sparse P) (probe : ∀t,Probe (P t)) (color : Bool) (small : Read G a x P) :
    List (Call n m) :=
  let tag := (fresh hn hm P sp probe color).value
  let L := (small tag.root tag.free).value
  [.gate false (first hn hm color), .child false tag.root,
    if L.root false=L.root true then .child true (L.root false) else .rich true]

theorem largeRich_exact (sp : Sparse P) (probe : ∀t,Probe (P t)) (color : Bool)
    (off : ∀t:T n m, t.isLeft=color → ¬Q t)
    (small : Read G a x P) (large : BridgeRichPermit.Allowed c a b e g Q)
    (rich : Unit → Work (Table G b)) (fee : Call n m → ℕ) :
    let actual := BridgeRichPermit.largeRich hn hm e g ord sp probe color off small large rich
    let tagged := BridgeRichPermit.largeRich hn hm e g ord sp (probeAt false fee probe) color off
      (fun t h => bump (small t h) (fee (.child false t)))
      (fun t h p => bump (large t h p) (fee (.child true t)))
      (fun _ => bump (rich ()) (fee (.rich true)))
    tagged.value = actual.value ∧
      tagged.ops=actual.ops+((largeRichCalls hn hm e g sp probe color small).map fee).sum := by
  dsimp only [BridgeRichPermit.largeRich,largeRichCalls]
  rw [fresh_bump]
  dsimp only [bump,Work.bind,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  split <;> simp_all <;> omega

/-- One rich small shore. The initial tag was chosen on the large side;
only a repeated large-root answer calls the small shore recursively. -/
def largeSparseCalls (sq : Sparse Q) (probe : ∀t,Probe (Q t)) (color : Bool)
    (off : ∀t:T n m, t.isLeft=color → ¬P t)
    (small : Read G a x P) (large : BridgeRichPermit.Allowed c a b e g Q)
    (full : Nonempty (BridgePacketTransfer.Full G a)) : List (Call n m) := by
  let tag := (fresh hn hm Q sq probe color).value
  have permit : BridgeRichPermit.Permit c a b e g tag.root := by
    obtain ⟨F⟩ := full
    exact BridgeRichPermit.richSmall e g ord tag.root (fun z hz => off z (hz.trans tag.side)) small F
  let R := (large tag.root tag.free permit).value
  exact [.gate true (first hn hm color), .child true tag.root,
    if R.root false=R.root true then .child false (R.root false) else .rich false]

theorem largeSparse_exact (sq : Sparse Q) (probe : ∀t,Probe (Q t)) (color : Bool)
    (off : ∀t:T n m, t.isLeft=color → ¬P t)
    (small : Read G a x P) (large : BridgeRichPermit.Allowed c a b e g Q)
    (rich : Unit → Work (Table G a)) (full : Nonempty (BridgePacketTransfer.Full G a)) (fee : Call n m → ℕ) :
    let actual := BridgeRichPermit.largeSparse hn hm e g ord sq probe color off small large rich full
    let tagged := BridgeRichPermit.largeSparse hn hm e g ord sq (probeAt true fee probe) color off
      (fun t h => bump (small t h) (fee (.child false t)))
      (fun t h p => bump (large t h p) (fee (.child true t)))
      (fun _ => bump (rich ()) (fee (.rich false))) full
    tagged.value=actual.value ∧
      tagged.ops=actual.ops+((largeSparseCalls hn hm e g ord sq probe color off small large full).map fee).sum := by
  dsimp only [BridgeRichPermit.largeSparse,largeSparseCalls]
  rw [fresh_bump]
  dsimp only [bump,Work.bind,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  split <;> simp_all <;> omega

def largeRichReceipt (sp : Sparse P) (probe : ∀t,Probe (P t)) (color : Bool)
    (off : ∀ t : T n m, t.isLeft=color → ¬Q t) (small : Read G a x P)
    (large : BridgeRichPermit.Allowed c a b e g Q) (rich : Unit → Work (Table G b)) :
    Receipt n m (Outcome G a b x y) where
  actual := BridgeRichPermit.largeRich hn hm e g ord sp probe color off small large rich
  log := Erased.mk {
    calls := largeRichCalls hn hm e g sp probe color small
    observed fee := BridgeRichPermit.largeRich hn hm e g ord sp (probeAt false fee probe) color off
      (fun t h => bump (small t h) (fee (.child false t)))
      (fun t h p => bump (large t h p) (fee (.child true t)))
      (fun _ => bump (rich ()) (fee (.rich true)))
    agrees := largeRich_exact hn hm e g ord sp probe color off small large rich }

def largeSparseReceipt (sq : Sparse Q) (probe : ∀t,Probe (Q t)) (color : Bool)
    (off : ∀ t : T n m, t.isLeft=color → ¬P t) (small : Read G a x P)
    (large : BridgeRichPermit.Allowed c a b e g Q) (rich : Unit → Work (Table G a))
    (full : Nonempty (BridgePacketTransfer.Full G a)) : Receipt n m (Outcome G b a y x) where
  actual := BridgeRichPermit.largeSparse hn hm e g ord sq probe color off small large rich full
  log := Erased.mk {
    calls := largeSparseCalls hn hm e g ord sq probe color off small large full
    observed fee := BridgeRichPermit.largeSparse hn hm e g ord sq (probeAt true fee probe) color off
      (fun t h => bump (small t h) (fee (.child false t)))
      (fun t h p => bump (large t h p) (fee (.child true t)))
      (fun _ => bump (rich ()) (fee (.rich false))) full
    agrees := largeSparse_exact hn hm e g ord sq probe color off small large rich full }


end

section
variable {x y : Fin G.nV} (hn : 2≤n) (hm : 2≤m)
    (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀t,Probe (P t)) (checkQ : ∀t,Probe (Q t))
    (mono : ∀u,P u → ∀v,P v → u.isLeft=v.isLeft)
    (left : Read G a x P) (covers : ∀ s (L : ShoreData G a x s), Covers s L P)

private def colorCalls {s : T n m} (L : ShoreData G a x s) : List (Call n m) :=
  if (checkP (L.root false)).value=true then [.gate false (L.root false)]
  else [.gate false (L.root false),.gate false (L.root true)]

private theorem color_charge {s : T n m} (L : ShoreData G a x s) (cover : Covers s L P)
    (fee : Call n m → ℕ) :
    absentColor L cover (probeAt false fee checkP) mono =
      bump (absentColor L cover checkP mono) (((colorCalls checkP L).map fee).sum) := by
  unfold absentColor colorCalls
  dsimp only [probeAt,bump]
  split <;> simp_all <;> first | rfl | (split <;> simp_all <;> omega)

private def separatedCalls {s : T n m} (L : ShoreData G a x s) (cover : Covers s L P) :
    List (Call n m) :=
  let color := (absentColor L cover checkP mono).value
  colorCalls checkP L ++ [.gate true (first hn hm color.val)]

private theorem separated_charge {s : T n m} (L : ShoreData G a x s) (cover : Covers s L P)
    (ne : L.root false≠L.root true) (fee : Call n m → ℕ) :
    separated hn hm sq (probeAt false fee checkP) (probeAt true fee checkQ) mono L cover ne =
      bump (separated hn hm sq checkP checkQ mono L cover ne)
        (((separatedCalls hn hm checkP mono L cover).map fee).sum) := by
  unfold separated separatedCalls
  rw [color_charge]
  dsimp only [bump,Work.bind]
  rw [fresh_bump]
  simp [bump]
  omega

private def retryCalls (z : T n m) : List (Call n m) :=
  let color := !z.isLeft
  let tag := (fresh hn hm P sp checkP color).value
  let L := (left tag.root tag.free).value
  [.gate false (first hn hm color),.child false tag.root] ++
    if L.root false=L.root true then [] else separatedCalls hn hm checkP mono L (covers _ L)

private theorem retry_charge (z : T n m) (known : Q z) (fee : Call n m → ℕ) :
    retryTag hn hm sp sq (probeAt false fee checkP) (probeAt true fee checkQ) mono
      (fun t h => bump (left t h) (fee (.child false t))) covers z known =
      bump (retryTag hn hm sp sq checkP checkQ mono left covers z known)
        (((retryCalls hn hm sp checkP mono left covers z).map fee).sum) := by
  unfold retryTag retryCalls
  rw [fresh_bump]
  dsimp only [bump,Work.bind]
  split <;> simp_all [bump, separated_charge] <;> omega

private def prepareCalls : List (Call n m) :=
  let tag := (fresh hn hm P sp checkP true).value
  let L := (left tag.root tag.free).value
  [.gate false (first hn hm true),.child false tag.root] ++
    if L.root false=L.root true then
      [.gate true (L.root false)] ++
        if (checkQ (L.root false)).value=true then retryCalls hn hm sp checkP mono left covers (L.root false)
        else []
    else separatedCalls hn hm checkP mono L (covers _ L)

private theorem prepare_charge (fee : Call n m → ℕ) :
    BridgeLargeTag.prepare hn hm sp sq (probeAt false fee checkP) (probeAt true fee checkQ) mono
      (fun t h => bump (left t h) (fee (.child false t))) covers =
      bump (BridgeLargeTag.prepare hn hm sp sq checkP checkQ mono left covers)
        (((prepareCalls hn hm sp checkP checkQ mono left covers).map fee).sum) := by
  unfold BridgeLargeTag.prepare prepareCalls
  rw [fresh_bump]
  simp only [bump_value,bump_ops,Work.bind]
  split
  · simp only [probe_value,probe_ops]
    split
    · rw [retry_charge]
      simp_all [bump] <;> omega
    · simp_all [bump] <;> omega
  · simp_all [separated_charge,bump] <;> omega

private def closingCalls (z : Plan G a x P Q) (r : ShoreData G b y z.tag) : List (Call n m) :=
  match z with
  | .link _ _ _ => []
  | .close _ _ _ _ _ => if r.root false=r.root true then [.child false (r.root false)] else []

private theorem closing_charge (fee : Call n m → ℕ) (z : Plan G a x P Q)
    (r : Work (ShoreData G b y z.tag)) :
    BridgeSelectedCall.completeAt (fun t h => bump (left t h) (fee (.child false t))) z
        (bump r (fee (.child true z.tag))) =
      bump (BridgeSelectedCall.completeAt left z r)
        (((.child true z.tag :: closingCalls z r.value).map fee).sum) := by
  cases z <;> simp only [BridgeSelectedCall.completeAt,closingCalls,Work.bind,bump] <;>
    first | (solve | simp <;> omega) | (split <;> simp_all <;> omega)

/-- Every test, every attempted small child, and the one selected large child
of the sparse/sparse schedule. The final small retry is present only when the
selected large answer closes at a repeated root. -/
def sparseCalls (right : ∀ z : Plan G a x P Q, Work (ShoreData G b y z.tag)) : List (Call n m) :=
  let z := (BridgeLargeTag.prepare hn hm sp sq checkP checkQ mono left covers).value
  prepareCalls hn hm sp checkP checkQ mono left covers ++ .child true z.tag :: closingCalls z (right z).value

theorem sparse_exact (right : ∀ z : Plan G a x P Q, Work (ShoreData G b y z.tag)) (fee : Call n m → ℕ) :
    let actual := BridgeSelectedCall.run hn hm sp sq checkP checkQ mono left covers right
    let tagged := BridgeSelectedCall.run hn hm sp sq (probeAt false fee checkP) (probeAt true fee checkQ) mono
      (fun t h => bump (left t h) (fee (.child false t))) covers
      (fun z => bump (right z) (fee (.child true z.tag)))
    tagged.value=actual.value ∧ tagged.ops=actual.ops+((sparseCalls hn hm sp sq checkP checkQ mono left covers right).map fee).sum := by
  dsimp only [BridgeSelectedCall.run,sparseCalls]
  rw [prepare_charge]
  simp only [bump_value,bump_ops,Work.bind]
  rw [closing_charge]
  simp [bump]
  omega
def sparseReceipt (right : ∀ z : Plan G a x P Q, Work (ShoreData G b y z.tag)) :
    Receipt n m (Outcome G a b x y) where
  actual := BridgeSelectedCall.run hn hm sp sq checkP checkQ mono left covers right
  log := Erased.mk {
    calls := sparseCalls hn hm sp sq checkP checkQ mono left covers right
    observed fee := BridgeSelectedCall.run hn hm sp sq (probeAt false fee checkP) (probeAt true fee checkQ) mono
      (fun t h => bump (left t h) (fee (.child false t))) covers
      (fun z => bump (right z) (fee (.child true z.tag)))
    agrees := sparse_exact hn hm sp sq checkP checkQ mono left covers right }

def richReceipt (l : Work (Table G a)) (r : Work (Table G b)) : Receipt n m (Outcome G a b x y) where
  actual := ⟨.close l.value r.value,l.ops+r.ops⟩
  log := Erased.mk {
    calls := [.rich false,.rich true]
    observed fee :=
      let L := bump l (fee (.rich false))
      let R := bump r (fee (.rich true))
      ⟨.close L.value R.value,L.ops+R.ops⟩
    agrees fee := ⟨rfl,by simp [bump]; omega⟩ }

end

end Multiflow.DoubleClique.Island.BridgeCallbackVisits
