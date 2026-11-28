import LinftySVP.Layered.Impl.Terminal.ReportTransaction
import LinftySVP.Layered.Impl.Terminal.PendingBudget

/-! From the pending report query through C11, the actual difference and
the C2 return. The original budget cell and updated incumbent are in the
same parent memory at the next dispatch. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose Moments

theorem Wallet.debited {a : Input} {w c : Window} {p : Request a .terminal} {m u : Memory} {dst n left fee : ℕ}
    (old : Wallet a w p dst n left m) (ret : Budget.ReturnState p w c dst n left fee m u) (space : Frame.spill p w+3 < c.ptr-1) :
    Wallet a w p dst n (left-fee) u := by
  let sp := Frame.spill p w
  have keep (i : ℕ) (hi : i < 3) : u (sp+i)=m (sp+i) := ret.saved _ (by omega) (by omega) (by dsimp [sp]; omega)
  exact ⟨ret.parent,ret.breakReg,ret.top,ret.input,(by simpa only [Nat.add_zero] using (keep 0 (by decide)).trans old.child),
    (keep 1 (by decide)).trans old.incumbent,(keep 2 (by decide)).trans old.sizeReg,ret.balance⟩

theorem report_iteration (s : Image) (own : Installed s) (ad : Adapters.Installed s)
    (guard : s.part .guard=Guard.code) (cand : s.part .candidate=Candidate.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window)
    (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (original best : Candidate a.B)
    (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID) (m : Memory) (temp dst left fee : ℕ) :
    let p := Request.terminal (a := a) d z xs ys original
    let sp := Frame.spill p w
    let c := childWindow p w (Site.spill p)
    let diff := (OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j
    s.available r p w → sized w a 8 p.payload → Wallet a w p dst (2*a.n) left m → m 4=1 →
    m (sp+4)=2 → m (sp+8)=fee → fee ≤ left → left ≤ Wcap a.n a.S →
    Report.Slots (m.update 244 sp) sp a.n (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst temp c.ptr →
    Packet.Stored m temp (Report.prefixWords a best) → sp+Machine.fixedSlots ≤ temp →
    dst=temp+1+(wordsB a.B).length → dst+2*a.n+2*a.n ≤ c.ptr-1 → c.ptr ≤ w.hi →
    ∃ u k, FuelPath (.seq (.seq (s.part .terminalQuery) (firstCall s)) (livePart s)) m u k ∧
      k ≤ pendingFuel+reportFuel a ∧ Wallet a w p dst (2*a.n) (left-fee) u ∧
      Packet.Stored u temp (Report.prefixWords a (Model.update best diff)) ∧ u 25=0 ∧
      ∀ t, sp ≤ t → t < c.ptr-1 → t≠sp+3 → (t < dst ∨ dst+4*a.n ≤ t) → u t=m t := by
  intro p sp c diff hc size wallet active phase price paid cap slots pre span layout fit room
  change sp+44 ≤ temp at span
  have hi := w.above
  have low : 257 < sp := by dsimp [sp,Frame.spill]; omega
  obtain ⟨v,k,e,call,b,ret⟩ := pending_budget s own ad guard r sm a w p hc size true m dst (2*a.n) left fee
    wallet cap (paid.trans cap) (by omega) (by omega) active phase (fun _ => price) (by intro h; cases h)
  have wallet' := wallet.debited ret (by change sp+3 < c.ptr-1; omega)
  have saved (t : ℕ) (lo : sp ≤ t) (hi : t < c.ptr-1) (ne : t≠sp+3) := ret.saved t lo hi ne
  have spill (k : ℕ) (hk : k < 44) (other : k≠3) : (v.update 244 sp) (sp+k)=(m.update 244 sp) (sp+k) := by
    simp [Finsupp.update_apply,show sp+k≠244 by omega,saved (sp+k) (by omega) (by omega) (by omega)]
  have slot : Report.Slots (v.update 244 sp) sp a.n _ _ dst temp c.ptr :=
    ⟨by simp [Machine.spill],(spill 5 (by decide) (by decide)).trans slots.left,(spill 6 (by decide) (by decide)).trans slots.right,
      (spill 1 (by decide) (by decide)).trans slots.incumbent,(spill 2 (by decide) (by decide)).trans slots.stride,
      (spill 37 (by decide) (by decide)).trans slots.dimension,(spill 7 (by decide) (by decide)).trans slots.template,
      (spill 0 (by decide) (by decide)).trans slots.childPtr⟩
  have end_ : temp+(Report.prefixWords a best).length=dst+2*a.n := by rw [Report.prefix_length,layout,basis_length]; omega
  have front : Packet.Stored v temp (Report.prefixWords a best) := fun t ht =>
    (saved (temp+t) (by omega) (by omega) (by omega)).trans (pre t ht)
  have on : v 3=1 := by simpa [Budget.flag,paid] using ret.flagReg
  have phase' := (saved (sp+4) (by omega) (by omega) (by omega)).trans phase
  obtain ⟨u,q,update,bq,out⟩ := report_update s own ad cand a w d z xs ys original best i j v temp dst (left-fee)
    size hc.1.2.2 wallet' on phase' slot front span layout fit room
  have keep (k : ℕ) (klo : k ≤ 3) := out.saved (sp+k) (by change sp ≤ sp+k; omega) (by change sp+k < c.ptr-1; omega) (by omega)
  have newWallet : Wallet a w p dst (2*a.n) (left-fee) u :=
    ⟨out.base,out.br,out.top,out.packet,(by simpa only [Nat.add_zero] using (keep 0 (by decide)).trans wallet'.child),
      (keep 1 (by decide)).trans wallet'.incumbent,(keep 2 (by decide)).trans wallet'.sizeReg,(keep 3 (by decide)).trans wallet'.balance⟩
  exact ⟨u,_,(show FuelPath _ _ _ _ from ⟨e,call⟩).seq update,by omega,newWallet,out.prep,out.status,
    fun t lo hi ne away => (out.saved t lo hi away).trans (saved t lo hi ne)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
