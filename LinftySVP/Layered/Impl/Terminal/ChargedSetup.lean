import LinftySVP.Layered.Impl.Terminal.EventAgreement
import LinftySVP.Layered.Impl.Terminal.EventAllowance
import LinftySVP.Layered.Impl.Terminal.SetupTransaction

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Seek Search.Terminal Moments

structure Context (s : Image) (r : Reduction) (x : ScanPacket) (d : Catalog x) : Prop where
  own : Installed s
  adapters : Adapters.Installed s
  guard : s.part .guard=Guard.code
  candidate : s.part .candidate=Candidate.code
  math : ReductionSpec r
  reportWords : ReportWordsBound r
  available : s.available r x.req x.w
  sized : sized x.w x.a 8 x.req.payload
  fits : x.Fits
  masks : ∀ i, (d.masks i).val=Occurrences.mask x i

def Continue (s : Image) (x : ScanPacket) (d : Catalog x) (fuel : ℕ) :=
  ∀ cash, cash < fuel → ∀ (mode : State x) (b : Candidate x.a.B) (clock : ℕ) (m : Memory),
    incumbent x.a b → LiveData d b cash m → mode.atMem d b m → Tail s x mode b cash clock m

theorem charged_setup {s r x d} (ctx : Context s r x d) {first : ℕ} {gr : Gr x} {gs : List (Gr x)} {m : Memory}
    {b : Candidate x.a.B} {cash clock : ℕ} (valid : incumbent x.a b) (v : LiveData d b cash m)
    (at_ : (State.setup first gr gs).atMem d b m) (ih : Continue s x d cash) : Tail s x (.setup first gr gs) b cash clock m := by
  obtain ⟨sub,loc,ready⟩ := at_
  have mem := sub.subset List.mem_cons_self
  obtain ⟨g,a,inputs,rep,next,_,_,after⟩ := reflected_group d v ctx.fits ctx.masks first gr gs sub loc ready
  have before := group_events gr gs first g rep
  let fee := groupFee x gr
  have size := group_reservation ctx.available.1.2.1 sub loc
  have cell : m (x.s+27)=(fee : ℤ) := by
    have eq := model_charge x mem
    rw [count_left x mem] at eq
    exact ready.price.trans (congrArg Int.ofNat eq)
  by_cases paid : fee ≤ cash
  · obtain ⟨t,k,head,bill,f,live,heap,ok,stage,nxt⟩ := setup_transaction s ctx.own ctx.adapters ctx.guard ctx.sized ctx.fits v a inputs
      next ready.active ready.phase cell paid
    have small : gs.Sublist (groupsOf x) := (List.sublist_cons_self ..).trans sub
    obtain ⟨u,j,mode,closed,go,frame,st,atNext,remain,ticks⟩ := checked_dispatch g false (i := 0) (k := 0)
      ctx.available.1.2.1 ctx.available.1.2.2 ctx.sized a ctx.fits live heap nxt ok stage (by intro eq; cases eq) gs small after
    change tailEvents x (g.pairsFrom 0 0) gs=_ at remain
    change j+mode.credit ≤ g.potential 0 0*GroupView.rowCost x.a.n+reservation x gs+61+GroupView.rowCost x.a.n+91 at ticks
    have decrease : cash-fee < cash := by have pos : 0 < fee := size.1; omega
    have later := ih (cash-fee) decrease mode b (clock+fee+if closed then 3 else 0) (u.update ctl 1) valid
      (data_control ctx.fits st) (state_control ctx.fits mode atNext)
    have all := regroup (regroup (head.seq (ctx.own.next.symm ▸ go)))
    have correct := setup_paid_model (.setup first gr gs) mode b cash clock fee closed _ before remain paid
    have price := group_execution_price rep mem
    apply join_live s ctx.fits ready.active all (f.trans frame) later correct
    change (k+j)+3+clock+mode.credit ≤ (clock+fee+(if closed then 3 else 0))+((1+(items x gr).length)*scanReserve x.a.n+reservation x gs)
    change _ ≤ fee+(1+(items x gr).length)*scanReserve x.a.n at price
    omega
  · obtain ⟨u,k,run,bill,frame,off,info⟩ := exact_refusal s ctx.own ctx.adapters ctx.guard x ctx.sized ctx.fits v false
      (Nat.lt_of_not_ge paid) size.2 ready.active ready.phase (by intro eq; cases eq) (fun _ => cell)
    have eq := setup_short_model (.setup first gr gs) b cash clock fee _ before (Nat.lt_of_not_ge paid)
    apply join_refused s ctx.fits valid ready.active run frame off info eq
    have hold := Nat.le_mul_of_pos_left (scanReserve x.a.n) (by omega : 0 < 1+(items x gr).length)
    change k+3 ≤ 3+((1+(items x gr).length)*scanReserve x.a.n+reservation x gs)
    have guard : guardCost=85 := by decide
    rw [guard] at bill; unfold scanReserve at *; omega

end LinftySVP.Layered.Main.Impl.Terminal.Execution
