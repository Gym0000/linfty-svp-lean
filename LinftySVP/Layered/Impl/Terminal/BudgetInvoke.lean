import LinftySVP.Layered.Impl.Terminal.Program
import LinftySVP.Layered.Impl.Terminal.BudgetReturn
import LinftySVP.Layered.Impl.Terminal.CallSim

/-! The complete prepare/enter/C11/leave/receive execution at reportBudget.
The parked incumbent and all other spill words except the work balance survive. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit Compose
open private Leaf.prepareRegisters Leaf.prepareCells from LinftySVP.Layered.Impl.Leaf.Limit

namespace Frame

theorem same_spill {a : Input} {p : Request a .terminal} {w c : Window} {old new : Memory} {out}
    (ret : Return p w c (saved p w c old) out new) (j : ℕ) (lo : spill p w ≤ j) (hi : j < c.ptr-1) :
    new j = old j := by
  have ix : j-spill p w < (saved p w c old).length := by
    simp only [saved,readArray,List.length_ofFn]; omega
  simpa [saved,readArray,Nat.add_sub_of_le lo] using ret.workspace (j-spill p w) ix

end Frame
namespace Budget

structure ReturnState {a : Input} (p : Request a .terminal) (w c : Window) (src n left fee : ℕ)
    (before after : Memory) : Prop where
  input : Packet.Stored after w.ptr ((p.payload.length : ℤ)::p.payload)
  saved : ∀ j, Frame.spill p w ≤ j → j < c.ptr-1 → j ≠ Frame.spill p w+3 → after j = before j
  balance : after (Frame.spill p w+3) = ((left-fee : ℕ) : ℤ)
  incumbent : after 16 = src
  count : after 18 = n
  statusReg : after 25 = status left fee
  flagReg : after 3 = flag left fee
  parent : after 0 = w.ptr
  breakReg : after 1 = 257
  top : after 2 = w.hi

private theorem stable_cell {w c : Window} {m u : Memory} (frame : SameOutside (stageWrites c) m u)
    {i : ℕ} (high : w.ptr ≤ i) (before : i < c.ptr-1) : u i = m i := by
  have above := w.above
  apply frame
  simp [stageWrites,Leaf.prepareWrites,Leaf.prepareRegisters,Leaf.prepareCells,Finset.mem_Ico]
  omega

private theorem stage_subset {w c : Window} (gap : w.ptr < c.ptr-1) (room : c.ptr+4 ≤ w.hi) :
    stageWrites c ⊆ footprint w := by
  intro i hi
  simp [stageWrites,Leaf.prepareWrites,Leaf.prepareRegisters,Leaf.prepareCells,Finset.mem_Ico] at hi
  simp [footprint,Finset.mem_Ico]; omega

theorem invoke (s : Image) (installed : Installed s) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (calls : s.CallAt r sm .reportBudget) (a : Input) (w : Window) (p : Request a .terminal)
    (hc : s.available r p w) (sz : sized w a p.levels p.payload) (left fee src n L : ℕ)
    (hl : left ≤ Wcap a.n a.S) (hf : fee ≤ Wcap a.n a.S) (bound : s.limit ≤ L)
    (st : State) (live : st.halted = false) (F : HProp) (owner : holds (CallSim.Owned w ∗ F) st.mem) :
    let c := childWindow p w (Site.spill p)
    let h := Frame.spill p w
    h+3 < c.ptr-1 → c.ptr+4 ≤ w.hi → src ≤ w.hi → n ≤ w.hi →
    st.mem 0 = w.ptr → st.mem 1 = 257 → st.mem 2 = w.hi → st.mem 7 = c.ptr →
    st.mem 9 = left → st.mem 10 = fee →
    Packet.Stored st.mem w.ptr ((p.payload.length : ℤ)::p.payload) →
    st.mem h = c.ptr → st.mem (h+1) = src → st.mem (h+2) = n →
    CallSim.SimAt w L (s.invoke .reportBudget (s.part .guard)) st
      (costed (Leaf.prepareCost+3+((enterOps+24+leaveOps)+(Leaf.receiveCost+20))) ())
      (fun _ u => ReturnState p w c src n left fee st.mem u ∧ holds (CallSim.Owned w ∗ F) u) := by
  intro c h gap room srcRoom lenRoom base br high child l f input cached srcCell lenCell
  have top : c.hi = w.hi := by simp only [c,childWindow,Window.atOffset]
  have before : w.ptr < h := by dsimp [h,Frame.spill]; omega
  have cheap : payloadBits a ≤ (w.env 0).width := (payload_fits_word a).trans (sz.2.trans (by simp [Window.env]; omega))
  have wb := Merge.work_width a hl hf
  have wl : bits (left : ℤ) ≤ (w.env 0).width := (wb _ (by simp [Request.payload])).trans cheap
  obtain ⟨u,stage,stageFrame,packed⟩ := prepare_path (w := w) (c := c) top (by omega) (by have := w.above; omega)
    (by omega) base br high child l f wl ((wb _ (by simp [Request.payload])).trans cheap)
  have preserved (j : ℕ) (low : w.ptr ≤ j) (lt : j < c.ptr-1) : u j = st.mem j :=
    stable_cell stageFrame low lt
  have front : Packet.Stored u w.ptr ((p.payload.length : ℤ)::p.payload) := by
    intro i hi
    have endAt : h = w.ptr+p.payload.length+1 := rfl
    exact (preserved _ (by omega) (by simp only [List.length_cons] at hi; omega)).trans (input i hi)
  let q := Request.workCheck (a := a) left fee
  have childSize := (Site.reportBudget.layout p q w sz trivial).2.2.2
  have stageHeap := Frame.staged_packet p q w c u (by omega) top childSize packed.parent packed.child
    packed.zero packed.link front packed.data
  have stageF := replaceSlice owner (fun _ => CallSim.owned_domain)
    (stageFrame.mono (stage_subset (by omega) room)) stageHeap
  let saved := Frame.saved p w c u
  obtain ⟨comp⟩ := budget_call s r sm calls a w p hc sz left fee hl hf saved (Frame.saved_room p w u) L bound
  unfold Image.invoke
  rw [installed.prepareBudget,installed.receiveBudget]
  apply CallSim.invoke live stage le_rfl stageF comp
  intro v hv
  have ret := Frame.read_return (holds_left hv)
  have recover (j : ℕ) (lo : h ≤ j) (hi : j < c.ptr-1) : v j = st.mem j :=
    (Frame.same_spill ret j lo hi).trans (preserved j (by omega) hi)
  have parent := ret.parent
  have read (i : ℕ) (ix : i < (workReply left fee).length) :
      v (c.ptr+1+i) = (workReply left fee)[i] := by
    have above := c.above
    simpa only [Finsupp.update_apply,ite_eq_right (show c.ptr+1+i ≠ 0 by omega)] using ret.child.word i ix
  have tag : v (c.ptr+1) = status left fee := by
    have hread := read 0 (by unfold workReply; split <;> simp)
    by_cases enough : fee ≤ left <;> simpa [workReply,status,enough] using hread
  have rem (enough : fee ≤ left) : v (c.ptr+2) = ((left-fee : ℕ) : ℤ) := by
    simpa [workReply,enough] using read 1 (by simp [workReply,enough])
  have info : ReturnInput w c p.payload.length src n left fee v :=
    ⟨parent,(Packet.head ret.input),(recover h le_rfl (by omega)).trans cached,
      (recover (h+1) (by omega) (by omega)).trans srcCell,
      (recover (h+2) (by omega) (by omega)).trans lenCell,tag,rem⟩
  have addr : w.ptr+p.payload.length+4 = h+3 := by rfl
  obtain ⟨t,k,path,paid,frame,dst,count,stat,go,balance⟩ := receive_path info (by rw [addr]; omega)
    (by omega) (Leaf.address_word srcRoom) (Leaf.address_word lenRoom) wl
  rw [addr] at frame balance
  have wsp : insert (h+3) bankWrites ⊆ footprint w := by
    intro j hj
    simp [bankWrites,show ctl = 256 by rfl] at hj
    simp [footprint]; omega
  have keep (j : ℕ) (lo : w.ptr ≤ j) (ne : j ≠ h+3) := frame j (by
    simp [ne,bankWrites,show ctl=256 by rfl]; have := w.above; omega)
  have parentInput : Packet.Stored t w.ptr ((p.payload.length : ℤ)::p.payload) := by
    intro i hi
    have upto : w.ptr+i < h := by dsimp [h,Frame.spill]; simp only [List.length_cons] at hi; omega
    exact (keep _ (by omega) (by omega)).trans (ret.input i hi)
  have bv : v 1 = 257 := by simpa only [Finsupp.update_apply,ite_eq_right (by decide : (1 : ℕ) ≠ 0)] using ret.child.brkReg
  have chTop : v 2 = (c.hi : ℤ) := by simpa only [Finsupp.update_apply,ite_eq_right (by decide : (2 : ℕ) ≠ 0)] using ret.child.top
  have tv := chTop.trans (congrArg Nat.cast top)
  refine ⟨t,k,path,paid,⟨parentInput,fun j lo hi ne => (keep j (by omega) ne).trans (recover j lo hi),
    balance,dst,count,stat,go,(frame 0 (by simp [bankWrites,show ctl=256 by rfl])).trans parent,
    (frame 1 (by simp [bankWrites,show ctl=256 by rfl])).trans bv,
    (frame 2 (by simp [bankWrites,show ctl=256 by rfl])).trans tv⟩,?_⟩
  exact replaceSlice hv (fun _ => CallSim.resumed_domain p w c u (by omega) top (by omega))
    (frame.mono wsp) ⟨t,rfl⟩

end Budget
end LinftySVP.Layered.Main.Impl.Terminal
