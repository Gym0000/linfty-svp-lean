import LinftySVP.Layered.Impl.Merge.LimitPass

/-! One report reservation, including both nested guards and the actual
coin kernel, on the same supported return of the installed visit text. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.ReportPass
open Algorithm Structured Kit Model Schedule VisitState
open Machine (Reg)

def bound (A : Instance) := ReportTest.bound A+203+(33+24*Buffer.width A)*A.n

def post (A : Instance) (c : Schedule.Cursor A) (acc : List (Vec A.n)) (cash : ℕ) (start z : Memory) :=
  SameOutside (footprint A.w) start z ∧ Returned A c acc cash (decode acc.length z) z

theorem passed (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (sz : A.size) (c : Schedule.Cursor A) {acc cash m} (h : Core A c acc cash m)
    (go : m 3=1) (status : m 66=0) :
    Nonempty (Prime.Execution A.w (BodyText.visit s) m (bound A)
      ((ReportTest.law A c.x c.y).map (VisitLaw.limit A.n acc.length)) (decode acc.length) (post A c acc cash m)) := by
  have p := Cursor.rows (c:=c) h.live.packet
  have room := Cursor.room c
  have high := A.w.above
  have endAt : A.b ≤ A.w.hi := h.live.packet.room
  have reg : 256 < A.w.hi := by have := (Parked.base_output A).1; omega
  have word := (WireFacts.payload_width call.2).2
  let e := (ReportTest.execute A call sz m h.live h.table c.x c.leftAddress c.rank c.occurrence c.id_get p.1 p.2
    h.row.left (by omega) (room.2.1.trans endAt) h.row.rank (by rw [←Key.left_key]; exact h.row.key)
    h.mode status (word _ (Cursor.membership c).1) (word _ (Cursor.membership c).2)).some
  let μ := ReportTest.law A c.x c.y
  let g (v : Answer Bool) := PMF.pure (VisitLaw.limit A.n acc.length v)
  let J := 202+(33+24*Buffer.width A)*A.n
  let Q (z : Memory) := SameOutside ReportTest.writes m z ∧ z 70=(A.right+c.occurrence.val*(2*A.n):ℕ) ∧
    z 3=Retention.flag (Draw.read z) ∧ z 66=Retention.stop (Draw.read z)
  have tail (v : Memory) (sv : Q v) : Nonempty (Prime.Execution A.w (Image.whenLive (BodyText.limit s)) v J (g (Draw.read v))
      (decode acc.length) (post A c acc cash m)) := by
    obtain ⟨f,ptr,flag,tag⟩ := sv
    have live := VisitState.test h f ptr tag (Work.ten A sz)
    obtain ⟨z,k,run,limit,fr,out⟩ := LimitPass.steps s ad guard A call sz c live ptr (Draw.read v) flag tag
    have ok := decode_eq c acc _ out.status out.core.len
    have done : post A c acc cash m z := ⟨(f.mono (Parked.test_fit _)).trans fr,ok.symm ▸ out⟩
    exact ⟨(Prime.Execution.deterministic run (decode acc.length) _ done _ ok).weaken limit (fun _ v => v)⟩
  let total := e.seq (g:=g) (fun v hv => (tail v hv).some)
  let b := Prime.Execution.ifTrue (3:Reg) (by change 0 < m 3; omega) reg
    (go ▸ Rank.address_word A.w (by omega : 1 ≤ A.w.hi)) total .skip
  have price (k n B : ℕ) : 1+(k+(202+(33+24*B)*n)) ≤ k+203+(33+24*B)*n := by omega
  exact ⟨b.weaken (price _ _ _) (fun _ p => p)⟩

private def denied (s : Image) {A : Instance} (c : Schedule.Cursor A) {acc cash m} (h : Core A c acc cash m)
    (off : m 3=0) (tag : m 66= -5) :
    Prime.Execution A.w (BodyText.visit s) m (bound A) (PMF.pure (.error .work)) (decode acc.length) (post A c acc cash m) := by
  have high := A.w.above
  have room : 256 < A.w.hi := by have := h.live.packet.room; omega
  have run := Steps.ifFalse (r:=(3:Reg)) (a:=Named.Stmt.seq Machine.test (Image.whenLive (BodyText.limit s))) (m:=m)
    (by change ¬ 0 < m 3; omega) room (off ▸ Nat.zero_le _) (Steps.skip A.w m)
  let z := m.update ctl 1
  have t : z 66=Retention.stop (.error .work) := (by simp [z,show ctl=256 from rfl,Finsupp.update_apply]; exact tag)
  have out : Returned A c acc cash (.error .work) z := ⟨control h,t⟩
  have ok := decode_eq c acc _ t out.core.len
  have stop : post A c acc cash m z := ⟨(SameOutside.refl _ m).update (by simp [footprint,show ctl=256 from rfl]) _,ok.symm ▸ out⟩
  exact (Prime.Execution.deterministic run _ _ stop _ ok).weaken (by unfold bound; omega) (fun _ v => v)

def cashAfter (A : Instance) (money : ℕ) := GuardBranches.balance money (Costs.fee A)
def reserved (s : Image) := Named.Stmt.seq (.seq Machine.query (BodyText.budget s)) (BodyText.visit s)

private theorem flags (money fee : ℕ) :
    (fee ≤ money → GuardBranches.live money fee=1 ∧ Work.status money fee=0) ∧
    (money < fee → GuardBranches.live money fee=0 ∧ Work.status money fee= -5) := by
  by_cases h : fee ≤ money <;> simp [GuardBranches.live,Work.status,h] <;> omega

theorem execute (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (sz : A.size) (c : Schedule.Cursor A) {acc money m} (h : Cursor.Ready A c acc money m) :
    Nonempty (Prime.Execution A.w (reserved s) m (199+bound A) (VisitLaw.decision A c acc.length money).value
      (decode acc.length) (post A c acc (cashAfter A money) m)) := by
  have fit := (A.req.listsFit_of_domain red call.1).2
  obtain ⟨v,i,run,ic,f,live,go,bal,tag,keep⟩ := Work.steps s ad guard A call sz false m h.carry.live h.carry.phase money h.carry.money
  have eqn : Work.requested A false=Costs.fee A := rfl
  rw [eqn] at go bal tag
  have core : Core A c acc (cashAfter A money) v := work h fit f live bal keep
  have p : Nonempty (Prime.Execution A.w (BodyText.visit s) v (bound A) (VisitLaw.decision A c acc.length money).value
      (decode acc.length) (post A c acc (cashAfter A money) v)) := by
    by_cases ok : Costs.fee A ≤ money
    · obtain ⟨one,zero⟩ := (flags money (Costs.fee A)).1 ok
      rw [VisitLaw.enough_value _ _ _ _ ok]
      exact passed s ad guard A call sz c core (go.trans one) (tag.trans zero)
    · obtain ⟨off,stop⟩ := (flags money (Costs.fee A)).2 (Nat.lt_of_not_ge ok)
      rw [VisitLaw.short_value _ _ _ _ (Nat.lt_of_not_ge ok)]
      exact ⟨denied s c core (go.trans off) (tag.trans stop)⟩
  let ex := Prime.Execution.before run p.some
  exact ⟨ex.weaken (Nat.add_le_add_right ic _) (fun z hz => ⟨(f.mono (Parked.work_fit A sz fit)).trans hz.1,hz.2⟩)⟩

end LinftySVP.Layered.Main.Impl.Merge.ReportPass
