import LinftySVP.Layered.Impl.Terminal.GroupSeed
import LinftySVP.Layered.Impl.Terminal.GroupWorkspace
import LinftySVP.Layered.Impl.Terminal.LoopBudget

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal Seek

theorem setup_step (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket) (hc : s.available r x.req x.w)
    (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) {d : Catalog x} {m : Memory} {b : Candidate x.a.B} {credit : ℕ}
    (v : LiveData d b credit m) (group_ : Setup d m) :
    ∃ fee, 0 < fee ∧ ∃ u j, FuelPath (firstBody s) m u j ∧ j ≤ x.loopFuel ∧ Decision d (credit-fee) u := by
  obtain ⟨first,head,tl,loc,ready,pos,len⟩ := group_
  let gr := GroupCount.front head.key (head::tl)
  let ls := GroupCount.leftCount x.left.length gr
  let units := GroupCount.charge x.a.n gr.length ls
  let fee := units*x.fee
  have charge : 0 < units := by dsimp only [units,GroupCount.charge]; split <;> positivity
  have capped := x.req.listsFit_of_domain r hc.1.2.1
  change x.left.length ≤ Lcap x.a.n ∧ x.right.length ≤ Lcap x.a.n at capped
  have total := congrArg List.length loc
  simp only [d.size,List.length_drop] at total
  have count : gr.length ≤ x.total := by change gr.length ≤ (head::tl).length at len; omega
  have bill := first_group_fits x.a.n x.a.S x.left.length x.right.length gr.length ls capped.1 capped.2 pos count
  have fw : fee ≤ Wcap x.a.n x.a.S := (Nat.le_add_left ..).trans bill
  have rate : m (x.s+27)=(fee : ℤ) := ready.price
  refine ⟨fee,(Nat.mul_pos charge x.fee_positive),?_⟩
  by_cases paid : fee ≤ credit
  · obtain ⟨g,linked,seeds,nxt,mode⟩ := group_seed d v fit first head tl loc ready
    obtain ⟨width,cap,order⟩ := fit.spill_limit
    have split := fit.split; have end_ := fit.parent
    obtain ⟨mid,k,e,check,bnd,ret⟩ := pending_budget s own ad gd r sm x.a x.w x.req hc sz false m x.areas.incumbent
      (2*x.a.n) credit fee v.wallet v.cap fw (by omega) (by omega) ready.active ready.phase (by intro h; cases h) (fun _ => rate)
    have after := v.guard fit ret
    have go : mid 3=1 := by simpa [Budget.flag,paid] using ret.flagReg
    have saved (j : ℕ) (lo : x.s ≤ j) (hi : j < x.c.ptr-1) (ne : j≠x.s+3) := ret.saved j lo hi ne
    have slot (i : ℕ) (hi : i < 44) (ne : i≠3) := saved (x.s+i) (by omega) (by omega) (by omega)
    have buf := d.buffer_room fit
    have built : g.Inputs mid := seeds.transport (fun j hj ne => by rw [linked.spill]; exact slot j hj ne)
      (fun j base lim => by rw [linked.records] at base; rw [linked.countBase] at lim; exact saved j (by omega) (by omega) (by omega))
    obtain ⟨t,k₂,report,b₂,info,heap,success,phase,next⟩ := group_live s own fit after linked built go
      ((slot 4 (by decide) (by decide)).trans ready.phase) ((slot 20 (by decide) (by decide)).trans nxt)
    obtain ⟨u,k₃,walk,b₃,out⟩ := after_next g false (i := 0) (k := 0) linked fit info heap next success phase (by intro bad; cases bad)
    have prefix_ : FuelPath (.seq (s.part .terminalQuery) (firstCall s)) m mid k := ⟨e,check⟩
    have tail : FuelPath (s.part .terminalNext) t u k₃ := own.next.symm ▸ walk
    exact ⟨u,_,body_join prefix_ ((show FuelPath _ _ _ _ from ⟨x.w,report⟩).seq tail),by unfold loopFuel; omega,out⟩
  · exact short s own ad gd r sm x hc sz fit v false fw (by omega) ready.active ready.phase (by intro h; cases h) (fun _ => rate)

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
