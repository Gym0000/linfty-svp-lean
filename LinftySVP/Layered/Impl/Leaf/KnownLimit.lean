import LinftySVP.Layered.Impl.Leaf.Descriptor
import LinftySVP.Layered.Impl.Leaf.PreciseGuard
import LinftySVP.Layered.Impl.Adapters

/-! The installed C11 code gives a uniform physical bound even when the
caller's unused spill words are arbitrary. The original active spill remains
parked across the actual enter, guard, leave, and receive instructions. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.KnownLimit

open Algorithm Structured Model Kit LimitCall
open private prepareRegisters prepareCells from LinftySVP.Layered.Impl.Leaf.Limit
open private flag_path load_parent flagOps scratch from LinftySVP.Layered.Impl.Adapters
open private words reply from LinftySVP.Layered.Impl.Guard

structure Installed (s : Image) : Prop where
  shim : LimitCall.Installed s
  guard : s.part .guard = Guard.code
  enter : s.enter .leafLimit = Adapters.enter .leafLimit
  leave : s.leave .leafLimit = Adapters.leave .leafLimit

private theorem enter_path {w c : Window} {m : Memory} (child : m 7 = c.ptr) (zero : m 8 = 0)
    (high : c.ptr < w.hi) :
    Steps w (Adapters.enter .leafLimit) m (m.update 0 c.ptr) 1 := by
  have above := c.above
  have safe : safeOp w m ((Named.Op.add (0 : Fin 256) 7 8).lower bank 0) := by
    change (∀ i ∈ [0,7,8], i < w.hi) ∧ ∀ z ∈ [m 7,m 8], bits z ≤ (w.env 0).width
    have v : addressBits c.ptr ≤ (w.env 0).width := address_word high.le
    simp [child,zero,v,show bits 0 = 0 from rfl]; omega
  simpa [Adapters.enter,Named.Op.lower,bank,Op.eval,child,zero] using
    (Steps.atom (.add (0 : Fin 256) 7 8) (by intro d h; cases h) safe)

private theorem rewindow {w c : Window} {t : Text} {m u : Memory} {k : ℕ}
    (sameHi : c.hi = w.hi) (sameWidth : c.width = w.width) (run : Steps c t m u k) :
    Steps w t m u k := by
  intro s hm
  obtain ⟨z,mem,pc,live,proof⟩ := run s hm
  refine ⟨z,mem,pc,live,?_⟩
  intro prog active placed L fit
  have p := proof prog active placed L fit
  exact ⟨p.run,by simpa only [Window.env,sameHi,sameWidth] using p.prefix,
    by simpa only [Window.unit,Window.env,sameHi,sameWidth] using p.time⟩

private def callWrites (c : Window) := PreciseGuard.writes c ∪ ({0,3,4,5} : Finset ℕ)

private theorem call_path (s : Image) (installed : Installed s) {w c : Window}
    {len cap : ℕ} {m : Memory} (ready : Prepared w c len cap m)
    (parent : w.ptr < c.ptr-1) (same : c.hi = w.hi) (width : c.width = w.width)
    (lenWidth : bits (len : ℤ) ≤ (w.env 0).width) (capWidth : bits (cap : ℤ) ≤ (w.env 0).width)
    (ten : 10 ≤ (w.env 0).width) :
    ∃ u k, Steps w (s.call .leafLimit (s.part .guard)) m u k ∧ k ≤ 28 ∧
      SameOutside (callWrites c) m u ∧ u 0 = w.ptr ∧ u 1 = 257 ∧ u 2 = w.hi ∧
      u (c.ptr+1) = (if len < cap then 0 else -4) := by
  have hi := ready.data.room
  change c.ptr+4 ≤ c.hi at hi
  have low := w.above
  have cb := c.above
  have cp : c.ptr < w.hi := by omega
  have wi : (c.env 0).width = (w.env 0).width := by simp only [Window.env,same,width]
  let v := m.update 0 c.ptr
  have start : Steps w (Adapters.enter .leafLimit) m v 1 := enter_path ready.child ready.zero cp
  have vf : SameOutside (callWrites c) m v :=
    (SameOutside.refl _ _).update (Finset.mem_union_right _ (by decide : 0 ∈ ({0,3,4,5} : Finset ℕ))) _
  obtain ⟨r,j,guard,jb,rf,packet⟩ := PreciseGuard.path c true len cap v ready.data
    (wi.symm ▸ lenWidth) (wi.symm ▸ capWidth) (wi.symm ▸ ten)
  have tag : r (c.ptr+1) = (if len < cap then 0 else -4) := by
    by_cases succeeds : len < cap
    · have p : PacketData c [0] r := by simpa [reply,succeeds] using packet
      have tag := p.word 0 (by simp)
      change r (c.ptr+1+0) = (0:ℤ) at tag
      simpa only [succeeds,ite_true,Nat.add_zero] using tag
    · have p : PacketData c [-4] r := by simpa [reply,succeeds] using packet
      have tag := p.word 0 (by simp)
      change r (c.ptr+1+0) = (-4:ℤ) at tag
      simpa only [succeeds,ite_false,Nat.add_zero] using tag
  obtain ⟨mark,mf,back,_⟩ := flag_path false w c r packet.base cp (by intro h; cases h)
  let t := evalBlock (flagOps false) r
  have below : c.ptr-1 ∉ callWrites c := by
    simp [callWrites,PreciseGuard.writes,Finset.mem_range,Finset.mem_Ico,show ctl = 256 from rfl]
    omega
  have frame : SameOutside (callWrites c) m r := vf.trans (rf.mono Finset.subset_union_left)
  have link : t (c.ptr-1) = w.ptr := (mf _ (by simp [scratch]; omega)).trans
    ((frame _ below).trans ready.backlink)
  have tail := load_parent (w := w) (c := c) (by omega) cp back link
  let u := t.update 0 w.ptr
  have step : Steps w (.seq (Adapters.enter .leafLimit) (.seq Guard.code (Adapters.leave .leafLimit))) m u
      (1+(j+(2+1))) := start.seq ((rewindow same width guard).seq (mark.seq tail))
  have final : SameOutside (callWrites c) m u :=
    (frame.trans (mf.mono (((by decide : scratch ⊆ ({0,3,4,5}:Finset ℕ))).trans Finset.subset_union_right))).update
      (Finset.mem_union_right _ (by decide)) _
  rw [Image.call,installed.enter,installed.leave,installed.guard]
  refine ⟨u,_,step,by omega,final,by simp [u],?_,?_,?_⟩
  · simpa [u,t,Finsupp.update_apply] using (mf 1 (by decide)).trans packet.brkReg
  · simpa [u,t,Finsupp.update_apply,same] using (mf 2 (by decide)).trans packet.top
  · have keep := mf (c.ptr+1) (by simp [scratch]; omega)
    simpa [u,t,Finsupp.update_apply,show c.ptr+1 ≠ 0 by omega] using keep.trans tag

theorem path (s : Image) (inst : Installed s) {w c : Window}
    {p len cap left : ℕ} {m : Memory}
    (cHigh : c.ptr+4 ≤ w.hi) (cLow : 258 < c.ptr)
    (near : w.ptr+p+3 < c.ptr-1) (hi : c.hi = w.hi) (width : c.width = w.width)
    (base : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi) (header : m w.ptr = p)
    (cReg : m 7 = c.ptr) (lReg : m 9 = len) (maxReg : m 10 = cap)
    (slot0 : m (w.ptr+p+1) = c.ptr) (slot1 : m (w.ptr+p+2) = left) (slot2 : m (w.ptr+p+3) = len)
    (lenBits : bits (len : ℤ) ≤ (w.env 0).width) (capBits : bits (cap : ℤ) ≤ (w.env 0).width)
    (leftBits : bits (left : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w (s.invoke .leafLimit (s.part .guard)) m u k ∧ k ≤ invokeCost ∧
      SameOutside (footprint w) m u ∧ Resumed c left len (if len < cap then 0 else -4) u ∧
      u 0 = w.ptr ∧ u 1 = 257 ∧ u 2 = w.hi ∧
      (∀ i, w.ptr ≤ i → i < c.ptr-1 → u i = m i) ∧ (∀ i, 20 ≤ i → i < 256 → u i = m i) := by
  have lo := w.above
  have cRoom : c.ptr+4 ≤ c.hi := hi.symm ▸ cHigh
  have addr : 9 ≤ addressBits (max w.hi 0) := by
    change (257:ℕ).size ≤ (max w.hi 0).size
    exact Nat.size_le_size (by omega)
  have pay : 10 ≤ (w.env 0).width := by
    change 10 ≤ w.width+addressBits (max w.hi 0)+2
    omega
  let tag : ℤ := if len < cap then 0 else -4
  have tagWidth : bits tag ≤ (w.env 0).width := by
    unfold tag
    split
    · exact Nat.zero_le _
    · exact address_word (addr := 4) (by omega)
  obtain ⟨u,pre,pf,data⟩ := prepare_path (w := w) (c := c) hi (by omega) cLow cRoom base brk top cReg lReg maxReg lenBits capBits
  obtain ⟨v,j,call,jb,cf,b0,b1,b2,ret⟩ := call_path s inst data (by omega) hi width lenBits capBits pay
  have below (i : ℕ) (low : w.ptr ≤ i) (hl : i < c.ptr-1) : v i = m i := by
    have p : i ∉ prepareWrites c := by
      simp [prepareWrites,prepareRegisters,prepareCells,Finset.mem_Ico]; omega
    have q : i ∉ callWrites c := by
      simp [callWrites,PreciseGuard.writes,Finset.mem_range,Finset.mem_Ico,show ctl = 256 from rfl]; omega
    exact (cf i q).trans (pf i p)
  obtain ⟨z,finish,ff,last⟩ := receive_path (w := w) (c := c) (p := p) (by omega) (by omega)
    b0 ((below _ le_rfl (by omega)).trans header) ((below _ (by omega) (by omega)).trans slot0)
    ((below _ (by omega) (by omega)).trans slot1) ((below _ (by omega) (by omega)).trans slot2)
    ret leftBits lenBits tagWidth
  have pset : prepareWrites c ⊆ footprint w := by
    intro i
    simp [prepareWrites,prepareRegisters,prepareCells,footprint,Finset.mem_range,Finset.mem_Ico]
    omega
  have cset : callWrites c ⊆ footprint w := by
    intro i
    simp [callWrites,PreciseGuard.writes,footprint,Finset.mem_range,Finset.mem_Ico,show ctl = 256 from rfl]
    omega
  have fset : receiveWrites ⊆ footprint w :=
    (by decide : receiveWrites ⊆ Finset.range 258).trans Finset.subset_union_left
  rw [Image.invoke,inst.shim.prepare_eq,inst.shim.receive_eq]
  refine ⟨z,prepareCost+(j+receiveCost),pre.seq (call.seq finish),?_,
    ((pf.mono pset).trans (cf.mono cset)).trans (ff.mono fset),last,
    (ff 0 (by decide)).trans b0,(ff 1 (by decide)).trans b1,(ff 2 (by decide)).trans b2,?_,?_⟩
  · change prepareCost+(j+receiveCost) ≤ prepareCost+(1+24+12)+receiveCost
    omega
  · intro i low high
    exact (ff i (by simp [receiveWrites]; omega)).trans (below i low high)
  · intro i low high
    have prep : i ∉ prepareWrites c := by
      simp [prepareWrites,prepareRegisters,prepareCells,Finset.mem_Ico]; omega
    have body : i ∉ callWrites c := by
      simp [callWrites,PreciseGuard.writes,Finset.mem_range,Finset.mem_Ico,show ctl = 256 from rfl]; omega
    exact (ff i (by simp [receiveWrites]; omega)).trans ((cf i body).trans (pf i prep))

end LinftySVP.Layered.Main.Impl.Leaf.KnownLimit
