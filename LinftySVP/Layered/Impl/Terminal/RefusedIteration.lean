import LinftySVP.Layered.Impl.Terminal.PendingBudget
import LinftySVP.Layered.Impl.Terminal.TerminalIterations
import LinftySVP.Layered.Impl.Terminal.Refused

/-! A failed charge at either live query preserves the current incumbent
through the actual C11 return, the skipped C2 arm and terminalNext. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose
open private stopWrites from LinftySVP.Layered.Impl.Terminal.Stop
open private Termination.assoc from LinftySVP.Layered.Impl.Terminal.TerminalIterations

theorem refused_iteration (s : Image) (own : Installed s) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window) (p : Request a .terminal)
    (hc : s.available r p w) (size : sized w a p.levels p.payload) (report : Bool)
    {m : Memory} {dst left fee : ℕ} {ws : List ℤ} (h : Wallet a w p dst ws.length left m) (value : Packet.Stored m dst ws)
    (lw : left ≤ Wcap a.n a.S) (fw : fee ≤ Wcap a.n a.S) (short : left < fee) (on : m 4=1) :
    let sp := Frame.spill p w
    let c := childWindow p w (Site.spill p)
    sp+3 < dst → dst+ws.length ≤ c.ptr-1 → c.ptr ≤ w.hi →
    m (sp+4)=(if report then 2 else 1) →
    (report=true → m (sp+8)=fee) → (report=false → m (sp+27)=fee) →
    ∃ u k, FuelPath (firstBody s) m u k ∧ k ≤ pendingFuel+7 ∧ u 4=0 ∧ End.Input w dst ws (-5) u := by
  intro sp c gap fit room phase f₁ f₂
  have above := w.above
  have high : w.ptr < sp := by dsimp [sp,Frame.spill]; omega
  obtain ⟨v,j,e,q,b,ret⟩ := pending_budget s own ad guard r sm a w p hc size report m dst ws.length left fee h
    lw fw (by omega) (by omega) on phase f₁ f₂
  have tag : v 25= -5 := by simpa [Budget.status,Nat.not_le_of_lt short] using ret.statusReg
  have flag : v 3=0 := by simpa [Budget.flag,Nat.not_le_of_lt short] using ret.flagReg
  obtain ⟨u,tail,f,off⟩ := refused_body_tail (w := w) (updateArm s) flag tag (by omega)
  have rest : FuelPath (.seq (livePart s) (s.part .terminalNext)) v u 7 := by
    rw [own.next]; exact ⟨w,tail⟩
  have step := Termination.assoc ((show FuelPath _ _ _ _ from ⟨e,q⟩).seq rest)
  have saved (i : ℕ) (hi : i < ws.length) : u (dst+i)=m (dst+i) :=
    (f _ (by simp [stopWrites,show ctl=256 by rfl]; omega)).trans (ret.saved (dst+i) (by change sp ≤ dst+i; omega) (by change dst+i < c.ptr-1; omega) (by omega))
  exact ⟨u,_,step,by omega,off,⟨(f 0 (by decide)).trans ret.parent,(f 1 (by decide)).trans ret.breakReg,
    (f 2 (by decide)).trans ret.top,(f 16 (by decide)).trans ret.incumbent,(f 18 (by decide)).trans ret.count,
    (f 25 (by decide)).trans tag,fun i hi => (saved i hi).trans (value i hi)⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
