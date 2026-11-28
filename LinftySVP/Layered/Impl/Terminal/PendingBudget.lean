import LinftySVP.Layered.Impl.Terminal.GroupBudgetFields
import LinftySVP.Layered.Impl.Terminal.GroupFunds

/-! The complete non-initial C11 round trip, at the actual pending query.
Its uniform fuel is the fixed query and guard sizes, in both payment modes. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Compose Directory
open private Termination.flat_run Termination.flatDet Termination.sim_post from LinftySVP.Layered.Impl.Terminal.FirstPass
open private Termination.combine Termination.enlarge from LinftySVP.Layered.Impl.Terminal.RawPath

def pendingFuel := 27+(lowered budgetText).size

theorem pending_budget (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window) (p : Request a .terminal)
    (hc : s.available r p w) (size : sized w a p.levels p.payload)
    (report : Bool) (m : Memory) (best n left fee : ℕ) (h : Wallet a w p best n left m)
    (lw : left≤Wcap a.n a.S) (fw : fee≤Wcap a.n a.S) (bestRoom : best≤w.hi) (nRoom : n≤w.hi)
    (active : m 4=1) :
    let sp := Frame.spill p w
    let c := childWindow p w (Site.spill p)
    m (sp+4)=(if report then 2 else 1) →
    (report=true → m (sp+8)=fee) → (report=false → m (sp+27)=fee) →
    ∃ (u : Memory) (k : ℕ) (e : Window), Steps e (.seq (s.part .terminalQuery) (firstCall s)) m u k ∧
      k ≤ pendingFuel ∧ Budget.ReturnState p w c best n left fee m u := by
  intro sp c phase price₁ price₂
  have le : p.levels=8 := by cases p; rfl
  have top : sp+8*page a.n a.S ≤ w.hi := le ▸ size.1
  have reserve := Machine.workspace_room a (l := 0) (r := 0) (Nat.zero_le _) (Nat.zero_le _)
  have big : 44+1≤page a.n a.S := by unfold Machine.used Machine.fixedSlots at reserve; omega
  have eqn : c.ptr=sp+page a.n a.S := by cases p <;> simp [sp,c,Frame.spill,childWindow,Window.atOffset,Site.spill]
  have above := w.above
  have low : 257<sp := by dsimp [sp,Frame.spill]; omega
  have W := (Query.budget_le_page a.n a.S).trans (by omega : page a.n a.S≤w.hi)
  obtain ⟨v,j,query,cost,f,child,balance,amount⟩ := Query.pending_path (w := w) (len := p.payload.length) (c := c.ptr)
    (left := left) (fee := fee) (setup := fee) report h.base (Packet.head h.packet) active
    h.child h.balance phase price₁ price₂ (by change sp+27 < _; omega) (by omega) (lw.trans W) (by simpa using fw.trans W)
  have keep (i : ℕ) (hi : 256 < i) := f i (by simp [Query.writes,show ctl=256 by rfl]; omega)
  have gp := fun i hi => (keep (w.ptr+i) (by omega)).trans (h.packet i hi)
  let st : State := {pc:=0,mem:=v,time:=0,peak:=0,halted:=false}
  have frame : holds (CallSim.Owned w ∗ emp) st.mem := by rw [sep_emp]; exact ⟨footprint w,v,rfl⟩
  have call := Budget.invoke s own r sm (Children.budget s ad gd r sm) a w p hc size left fee best n s.limit lw fw le_rfl
    st rfl emp frame (by change sp+3 < c.ptr-1; omega) (by change c.ptr+4≤_; omega) bestRoom nRoom
    ((f 0 (by decide)).trans h.base) ((f 1 (by decide)).trans h.breakReg) ((f 2 (by decide)).trans h.top)
    child balance (by simpa using amount) gp ((keep _ (by change 256 < sp; omega)).trans h.child)
    ((keep _ (by change 256 < sp+1; omega)).trans h.incumbent) ((keep _ (by change 256 < sp+2; omega)).trans h.sizeReg)
  obtain ⟨u,k,raw,bnd⟩ := Termination.flat_run budgetText (by decide) v
  obtain ⟨e,path⟩ := raw.realize
  have stop : Steps e (firstCall s) v u k := by rw [firstCall,budget_text s own ad gd]; exact path
  obtain ⟨_,ret,_⟩ := Termination.sim_post (st := st) stop call
  obtain ⟨a₁,a₂,w₁,w₂⟩ := Termination.combine w e
  have joined := (Termination.enlarge query a₁ w₁).seq (Termination.enlarge stop a₂ w₂)
  rw [own.query]
  refine ⟨u,_,_,joined,by unfold pendingFuel; omega,⟨ret.input,?_,ret.balance,ret.incumbent,ret.count,
    ret.statusReg,ret.flagReg,ret.parent,ret.breakReg,ret.top⟩⟩
  intro i il ih ne
  exact (ret.saved i il ih ne).trans (keep _ (by change sp ≤ i at il; omega))

end LinftySVP.Layered.Main.Impl.Terminal.Termination
