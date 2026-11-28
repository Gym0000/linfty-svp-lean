import LinftySVP.Layered.Impl.Terminal.ChargedSetup
import LinftySVP.Layered.Impl.Terminal.ExactReport

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Seek Search.Terminal Moments

theorem charged_pair {s r x d} (ctx : Context s r x d) (g : View x) {i k : ℕ} (hi : i < g.lefts.length) (j : Fin x.right.length)
    (gs : List (Gr x)) {m : Memory} {b : Candidate x.a.B} {cash clock : ℕ} (inc : incumbent x.a b) (v : LiveData d b cash m)
    (at_ : (State.pair g i k hi j gs).atMem d b m) (ih : Continue s x d cash) : Tail s x (.pair g i k hi j gs) b cash clock m := by
  obtain ⟨a,heap,next,ticket,addr,bound,sub,loc⟩ := at_
  let mode := State.pair g i k hi j gs
  let pair : Vec x.a.n × Vec x.a.n := ((L x).value (g.lefts[i]'hi),(R x).value j)
  let diff := pair.1-pair.2
  have head : mode.events=Events.Event.report pair::tailEvents x (g.pairsFrom i (k+1)) gs := rfl
  have phase : m (x.s+4)=2 := by simpa only [a.spill] using addr.phase
  have rate : m (x.s+8)=(x.fee : ℤ) := v.backing.slots (8,x.fee) (by simp [Catalog.fields])
  by_cases paid : x.fee ≤ cash
  · obtain ⟨t,k₁,run,cost,f,live,table,off,ok,stage,row,pos⟩ := exact_report s ctx.own ctx.adapters ctx.guard ctx.candidate
      ctx.math ctx.reportWords ctx.available ctx.sized ctx.fits hi j v inc a heap next ticket addr paid
    obtain ⟨u,k₂,more,closed,go,fr,post,atNext,rest,bill⟩ := checked_dispatch g true (i := i) (k := k) ctx.available.1.2.1 ctx.available.1.2.2
      ctx.sized a ctx.fits live table off ok stage (fun _ => ⟨hi.le,bound,row,pos⟩) gs sub loc
    change tailEvents x (g.pairsFrom i (k+1)) gs=_ at rest
    change k₂+more.credit ≤ g.potential i (k+1)*GroupView.rowCost x.a.n+reservation x gs+61+GroupView.rowCost x.a.n+91 at bill
    have smaller : cash-x.fee < cash := by have pos := x.fee_positive; omega
    have valid : incumbent x.a (Model.update b diff) := (Model.update_norm b diff).trans inc
    have future := ih (cash-x.fee) smaller more (Model.update b diff) (clock+2*x.fee+if closed then 3 else 0) (u.update ctl 1)
      valid (data_control ctx.fits post) (state_control ctx.fits more atNext)
    have joined := regroup (regroup (run.seq (ctx.own.next.symm ▸ go)))
    have agrees := report_paid_model mode more b cash clock closed pair _ head rest paid
    have limit := report_budget ctx.math ctx.available.1.2.1.1 b diff
    apply join_live s ctx.fits addr.active joined (f.trans fr) future agrees
    change (k₁+k₂)+3+clock+more.credit ≤ (clock+2*x.fee+(if closed then 3 else 0))+(g.potential i (k+1)*GroupView.rowCost x.a.n+reservation x gs)
    change k₁ ≤ 27+guardCost+((84+60*rowBits x.a x.grid)*x.a.n+45+updateCost x.a b diff) at cost
    omega
  · obtain ⟨u,t,run,bill,frame,off,out⟩ := exact_refusal s ctx.own ctx.adapters ctx.guard x ctx.sized ctx.fits v true
      (Nat.lt_of_not_ge paid) x.fee_affordable addr.active phase (fun _ => rate) (by intro no; cases no)
    have eq := report_short_model mode b cash clock pair _ head (Nat.lt_of_not_ge paid)
    apply join_refused s ctx.fits inc addr.active run frame off out eq
    have fee : 16*scanReserve x.a.n ≤ x.fee := reserve_small x.a.n x.a.S
    have guard : guardCost=85 := by decide
    rw [guard] at bill; unfold scanReserve at fee; omega

theorem all_events {s r x d} (ctx : Context s r x d) (cash : ℕ) (mode : State x) (b : Candidate x.a.B) (clock : ℕ) {m : Memory}
    (inc : incumbent x.a b) (live : LiveData d b cash m) (ready : mode.atMem d b m) : Tail s x mode b cash clock m := by
  induction cash using Nat.strong_induction_on generalizing mode b clock m with
  | h cash ih =>
    have smaller : Continue s x d cash := fun left lt next best ticks v valid data mem => ih left lt next best ticks valid data mem
    cases mode with
    | done => exact done_tail s ctx.fits inc ready
    | setup first gr gs => exact charged_setup ctx inc live ready smaller
    | pair g i k hi j gs => exact charged_pair ctx g hi j gs inc live ready smaller

end LinftySVP.Layered.Main.Impl.Terminal.Execution
