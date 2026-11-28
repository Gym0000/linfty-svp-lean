import LinftySVP.Layered.Impl.Terminal.AfterNext
import LinftySVP.Layered.Impl.Terminal.RefusedIteration
import LinftySVP.Layered.Impl.Terminal.DebitLoop

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Seek
open private Termination.assoc from LinftySVP.Layered.Impl.Terminal.TerminalIterations

def loopFuel (x : ScanPacket) := pendingFuel+reportFuel x.a+(Heavy.Builder.stageSteps x.a.n x.right.length+27)+
  (GroupView.seekFuel x.a.n x.total+36)+7

theorem fee_positive (x : ScanPacket) : 0 < x.fee := Implementation.ClosureThreshold.price_pos _ _
theorem fee_affordable (x : ScanPacket) : x.fee ≤ Wcap x.a.n x.a.S := by
  simpa [fee] using Bootstrap.first_reservation x.a.n x.a.S 0 0 (Nat.zero_le _) (Nat.zero_le _)

theorem short (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket) (hc : s.available r x.req x.w)
    (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) {d : Catalog x} {m : Memory} {b : Candidate x.a.B}
    {left fee : ℕ} (live : LiveData d b left m) (report : Bool) (fw : fee ≤ Wcap x.a.n x.a.S) (short_ : left < fee)
    (active : m 4=1) (phase : m (x.s+4)=(if report then 2 else 1))
    (price : report=true → m (x.s+8)=fee) (cost : report=false → m (x.s+27)=fee) :
    ∃ u k, FuelPath (firstBody s) m u k ∧ k ≤ x.loopFuel ∧ Decision d (left-fee) u := by
  obtain ⟨room,cap,order⟩ := fit.spill_limit
  have split := fit.split
  have wallet : Wallet x.a x.w x.req x.areas.incumbent (wordsV b.val).length left m := by rw [vector_length]; exact live.wallet
  obtain ⟨u,k,go,pay,stop,packet⟩ := refused_iteration s own ad gd r sm x.a x.w x.req hc sz report wallet (live.current fit)
    live.cap fw short_ active (by change x.s+3 < x.areas.incumbent; omega)
    (by change x.areas.incumbent+(wordsV b.val).length ≤ x.c.ptr-1; rw [vector_length]; omega) fit.parent phase price cost
  exact ⟨u,k,go,by unfold loopFuel; omega,Or.inl ⟨stop,b,-5,packet⟩⟩

theorem body_join {s : Image} {m v u : Memory} {k j : ℕ}
    (p : FuelPath (.seq (s.part .terminalQuery) (firstCall s)) m v k)
    (q : FuelPath (.seq (livePart s) (s.part .terminalNext)) v u j) : FuelPath (firstBody s) m u (k+j) :=
  Termination.assoc (p.seq q)

theorem report_body_join (s : Image) (own : Installed s) {m v u : Memory} {k j : ℕ}
    (p : FuelPath (.seq (.seq (s.part .terminalQuery) (firstCall s)) (livePart s)) m v k)
    (q : FuelPath terminalNext v u j) : FuelPath (firstBody s) m u (k+j) := by
  exact Termination.assoc (Termination.assoc (p.seq (own.next.symm ▸ q)))

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
