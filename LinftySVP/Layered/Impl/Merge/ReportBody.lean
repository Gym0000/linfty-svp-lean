import LinftySVP.Layered.Impl.Merge.ReportPass

/-! The full report body, including exit or transfer to the actual successor
row. The same return both identifies the logical branch and restores the caller. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.ReportBody
open Algorithm Structured Kit Model Schedule VisitState
open private BodyText.assoc from LinftySVP.Layered.Impl.Merge.BodyText

def charge (A : Instance) (c : Schedule.Cursor A) := Costs.body A+Costs.row A*(c.tail.length+1-Cursor.leftAfter c)

def outcome (A : Instance) (c : Schedule.Cursor A) (acc : List (Vec A.n)) (money : ℕ) (z : Memory) : Answer Bool → Prop
  | .error e => Cursor.Closed A acc (some e) z
  | .ok b => Cursor.Future A c.pending (Cursor.leftAfter c) (VisitLaw.nextAcc c acc b) (money-Costs.fee A) z

def post (A : Instance) (c : Schedule.Cursor A) (acc : List (Vec A.n)) (money : ℕ) (m z : Memory) :=
  SameOutside (footprint A.w) m z ∧ outcome A c acc money z (decode acc.length z)

def attested {α : Type} {w t m k} {μ : PMF α} {read : Memory → α} {post : Memory → Prop}
    (p : Prime.Execution w t m k μ read post) :
    Prime.Execution w t m k μ read (fun z => post z ∧ read z ∈ μ.support) :=
  { p with after := fun s h z hz => ⟨p.after s h z hz,(p.distribution s h) ▸
      (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩⟩ }

private theorem advance_read {A : Instance} (c : Schedule.Cursor A) (acc : List (Vec A.n)) {v z : Memory}
    (result : Answer Bool) (sv : v 66 = Retention.stop result) (count : v 63 = ((after c acc result).length:ℤ))
    (equal : z 66=v 66 ∧ z 63=v 63) : decode acc.length z = result :=
  decode_eq c acc result (equal.1.trans sv) (equal.2.trans count)

private theorem read_future {A : Instance} {c : Schedule.Cursor A} {acc money v z b}
    (old : Returned A c acc (ReportPass.cashAfter A money) (.ok b) v)
    (next : Cursor.Future A c.pending (Cursor.leftAfter c) (VisitLaw.nextAcc c acc b) (ReportPass.cashAfter A money) z) :
    decode acc.length z=.ok b := by
  have eqn : z 66=v 66 ∧ z 63=v 63 := by
    rcases next with ⟨endRow,_⟩|⟨d,h,_,_⟩
    · exact ⟨endRow.status.trans old.status.symm,endRow.count.trans old.core.len.symm⟩
    · exact ⟨h.carry.status.trans old.status.symm,h.carry.len.trans old.core.len.symm⟩
  exact advance_read c acc _ old.status old.core.len eqn

private theorem next (A : Instance) {red} (call : A.callable red) (sz : A.size) (c : Schedule.Cursor A) {acc money m v}
    (h : ReportPass.post A c acc (ReportPass.cashAfter A money) m v)
    (supported : decode acc.length v ∈ (VisitLaw.decision A c acc.length money).value.support) :
    ∃ z k, Steps A.w Machine.next v z k ∧ k ≤ 24+Costs.row A*(c.tail.length+1-Cursor.leftAfter c) ∧
      post A c acc money m z ∧ decode acc.length z=decode acc.length v := by
  obtain ⟨f,current⟩ := h
  cases eq : decode acc.length v with
  | error e =>
    rw [eq] at current
    obtain ⟨z,p,fr,closed⟩ := Cursor.halt e current.core.live current.core.out current.core.len current.status
    have dec := advance_read c acc (.error e) current.status current.core.len
      ⟨closed.status.trans current.status.symm,closed.count.trans current.core.len.symm⟩
    exact ⟨_,_,p,by omega,⟨f.trans (fr.mono (Parked.small _)),by rw [dec]; exact closed⟩,dec⟩
  | ok b =>
    rw [eq] at current supported
    have enough : Costs.fee A ≤ money := by
      by_contra! short
      rw [VisitLaw.short_value _ _ _ _ short] at supported
      cases (PMF.mem_support_pure_iff ..).mp supported
    have data := current.core
    have paid : ReportPass.cashAfter A money=money-Costs.fee A := by unfold ReportPass.cashAfter GuardBranches.balance; exact ite_eq_left enough
    have base : Cursor.Carry A (VisitLaw.nextAcc c acc b) (ReportPass.cashAfter A money) v :=
      ⟨data.live,data.table,data.out,data.cash,data.len,data.mode,current.status⟩
    obtain ⟨z,k,run,cost,fr,ready⟩ := Cursor.advance call sz c base data.row
    have dec := read_future current ready
    exact ⟨_,_,run,cost,⟨f.trans (fr.mono (Parked.small _)),by rw [dec]; unfold outcome; rw [←paid]; exact ready⟩,dec⟩

private theorem full_text (s : Image) : Sequence.Equivalent (.seq (ReportPass.reserved s) Machine.next) (BodyText.body s) :=
  fun p => (BodyText.assoc _ _ _ p).trans (BodyText.grouped s p)

theorem execute (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (sz : A.size) (c : Schedule.Cursor A) {acc money m} (h : Cursor.Ready A c acc money m) :
    Nonempty (Prime.Execution A.w (BodyText.body s) m (charge A c) (VisitLaw.decision A c acc.length money).value
      (decode acc.length) (post A c acc money m)) := by
  let e := attested (ReportPass.execute s ad guard A call sz c h).some
  let J := 24+Costs.row A*(c.tail.length+1-Cursor.leftAfter c)
  have tail (v : Memory) (hv : ReportPass.post A c acc (ReportPass.cashAfter A money) m v ∧
      decode acc.length v ∈ (VisitLaw.decision A c acc.length money).value.support) :
      Nonempty (Prime.Execution A.w Machine.next v J (PMF.pure (decode acc.length v)) (decode acc.length) (post A c acc money m)) := by
    obtain ⟨z,k,run,kc,done,same⟩ := next A call sz c hv.1 hv.2
    exact ⟨(Prime.Execution.deterministic run _ _ done _ same).weaken kc (fun _ v => v)⟩
  let full := e.seq (g:=PMF.pure) (fun v hv => (tail v hv).some)
  have K (n d B s : ℕ) : 199+(65*n+d+29+203+(33+24*B)*n)+(24+s) ≤ 700+65*n+d+(33+24*B)*n+s := by omega
  let yes := full.weaken (K A.n (Draw.bound A.a) (Buffer.width A) _) (fun _ v => v)
  exact ⟨by simpa only [charge,Costs.body,PMF.bind_pure] using BodyText.transport (full_text s) yes⟩

end LinftySVP.Layered.Main.Impl.Merge.ReportBody
