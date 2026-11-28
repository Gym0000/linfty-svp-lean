import LinftySVP.Layered.Impl.Terminal.InstalledLayout
import LinftySVP.Layered.Impl.Terminal.Template
import LinftySVP.Layered.Impl.Terminal.Frame

/-! Connect the original input layout, two actual template copies and the
first guard argument reload. Both the untouched caller frame and every
parked layout field refer to the same final memory. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Layout
open Algorithm Structured Model Kit

structure GuardReady (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n)
    (xs ys : List (Vec a.n)) (b : Candidate a.B) (m : Memory) : Prop where
  packet : PacketData w (Request.terminal (a := a) d z xs ys b).payload m
  prices : Bootstrap.PriceCells a (Frame.spill (.terminal d z xs ys b) w) m
  wire : Parked (Frame.spill (.terminal d z xs ys b) w) (wireBindings w a.n d.gamma.p xs.length ys.length) m
  arena : let s := Frame.spill (.terminal d z xs ys b) w
          Parked s (areaBindings (areas s a.n xs.length ys.length)) m
  template : let s := Frame.spill (.terminal d z xs ys b) w
             Packet.Stored m (areas s a.n xs.length ys.length).template (Report.prefixWords a b)
  child : m 7 = ((childWindow (.terminal (a := a) d z xs ys b) w 1).ptr : ℤ)
  balance : m 9 = (Wcap a.n a.S : ℤ)
  amount : m 10 = (((1+xs.length+ys.length)*overhead a.n a.S : ℕ) : ℤ)

private theorem template_slots {w s n p l r m} (a : Areas) (eqn : a=areas s n l r)
    (wi : Parked s (wireBindings w n p l r) m) (ar : Parked s (areaBindings a) m) :
    Template.Slots m s a.template (mat n) (stride n) := by
  refine ⟨ar ⟨(7,166),a.template⟩ (by simp [areaBindings]),?_,
    wi ⟨(38,152),mat n⟩ (by simp [wireBindings]),wi ⟨(2,151),stride n⟩ (by simp [wireBindings])⟩
  exact eqn ▸ ar ⟨(1,167),a.incumbent⟩ (by simp [areaBindings])

private theorem layout_frame {w : Window} {s : ℕ} (low : w.ptr ≤ s) (room : s+Machine.fixedSlots ≤ w.hi) :
    changed s ⊆ footprint w := by
  intro j h
  simp only [changed,Finset.mem_union,storeWrites,Finset.mem_insert,List.mem_toFinset,List.mem_map] at h
  rcases h with (((h|h)|h)|(h|h))
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [reg] at h; omega))
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp at h; omega))
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [setupRegs] at h; omega))
  all_goals rcases h with rfl|⟨e,he,rfl⟩
  all_goals first | exact Finset.mem_union_left _ (by decide) |
    apply Finset.mem_union_right; apply Finset.mem_Ico.mpr
  · have lim := (wire_legal e he).1; omega
  · have lim := (area_legal e he).1; omega

theorem remainder_path {a : Input} {red : Reduction} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m)
    (dom : (Request.terminal (a := a) d z xs ys b).domain red)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK)
    (prices : Bootstrap.Prices a (Frame.spill (.terminal d z xs ys b) w) m) :
    ∃ u, Steps w Bootstrap.queryRemainder m u (158+8*(wordsB a.B).length+8*(wordsV b.val).length) ∧
      SameOutside (footprint w) m u ∧ GuardReady a w d z xs ys b u := by
  let p := Request.terminal (a := a) d z xs ys b
  let s := Frame.spill p w
  let ar := areas s a.n xs.length ys.length
  let t := ar.template
  let endAddr := t+1+(wordsB a.B).length+(wordsV b.val).length
  have above := w.above
  have high : w.ptr<s := by dsimp [s,Frame.spill]; omega
  have beginEq : t=s+Machine.fixedSlots := rfl
  have cap := p.listsFit_of_domain red dom
  have used := Machine.workspace_room a cap.1 cap.2
  have room : s+page a.n a.S ≤ w.hi := by have := sz.1; dsimp [s,Frame.spill,p]; omega
  have slots : s+Machine.fixedSlots ≤ w.hi := by unfold Machine.used at used; omega
  have fits : endAddr ≤ w.hi := by
    dsimp only [endAddr]
    rw [mat_length,vector_length,beginEq]
    have headSize : Machine.fixedSlots+(2+2*a.n*a.n+4*a.n) ≤ Machine.used a.n xs.length ys.length := by
      unfold Machine.used; omega
    rw [Nat.mul_assoc 2 a.n a.n] at headSize
    unfold mat
    omega
  obtain ⟨put,fp,pkt,ready⟩ := layout_path data dom sz wide prices
  have words := template_slots ar rfl ready.original ready.allocated
  rw [← mat_length a,show stride a.n=(wordsV b.val).length from (vector_length b.val).symm] at words
  obtain ⟨v,copy,fc,prefixData⟩ := Template.init_path pkt sz wide ready.prices.constants words beginEq.ge fits
  have narrow (j : ℕ) (heap : 256 < j) (lt : j<t) := fc j (by simp [Template.changes,Template.registers,show ctl=256 by rfl]; omega)
  have small (j : ℕ) (lo : j≤256) (reg : j ∉ Template.registers) := fc j (by
    simp only [Template.changes,Finset.mem_union,Finset.mem_Ico,not_or]
    exact ⟨reg,by omega⟩)
  have cp := ready.prices.fields
  have stayed : Bootstrap.PriceCells a s v :=
    ⟨(narrow _ (by omega) (by unfold Machine.fixedSlots at beginEq; omega)).trans cp.child,
     (narrow _ (by omega) (by unfold Machine.fixedSlots at beginEq; omega)).trans cp.balance,
     (narrow _ (by omega) (by unfold Machine.fixedSlots at beginEq; omega)).trans cp.fee,
     (narrow _ (by omega) (by unfold Machine.fixedSlots at beginEq; omega)).trans cp.pitch⟩
  have stored := ready.original ⟨(30,165),((xs.length+ys.length : ℕ) : ℤ)⟩ (by simp [wireBindings])
  obtain ⟨args,fd,child,balance,amount,_⟩ := Bootstrap.original_arguments dom sz stayed
    ((small 244 (by decide) (by decide)).trans ready.prices.constants.spill)
    ((small 241 (by decide) (by decide)).trans ready.prices.constants.one)
    ((narrow (s+30) (by omega) (by unfold Machine.fixedSlots at beginEq; omega)).trans stored)
  let u := evalBlock Bootstrap.finalQueryOps v
  have heap (j : ℕ) (lo : 256 < j) (lt : j<t) := (fd j (by simp [Bootstrap.argWrites]; omega)).trans (narrow j lo lt)
  have keep (j : ℕ) (lo : j≤256) (reg : j ∉ Template.registers) (other : j ∉ Bootstrap.argWrites) :=
    (fd j other).trans (small j lo reg)
  have orig : PacketData w p.payload u :=
    ⟨(keep 0 (by decide) (by decide) (by decide)).trans pkt.base,(keep 1 (by decide) (by decide) (by decide)).trans pkt.brkReg,
     (keep 2 (by decide) (by decide) (by decide)).trans pkt.top,(heap 257 (by decide) (by omega)).trans pkt.brk,pkt.room,
     (heap w.ptr (by omega) (by omega)).trans pkt.head,fun i hi => (heap _ (by omega) (by dsimp [s,Frame.spill] at high beginEq; omega)).trans (pkt.word i hi)⟩
  have wkeep {bs : List Binding} {fs : List Field} (mapEq : bs.map Binding.field=fs)
      (allowed : ∀ e ∈ fs, e.1<Machine.fixedSlots ∧ e.2.val ≠ 245)
      (read : Parked s bs _) : Parked s bs u := fun e he => by
    have lim := (allowed e.field (mapEq ▸ List.mem_map.mpr ⟨e,he,rfl⟩)).1
    exact (heap _ (by omega) (by omega)).trans (read e he)
  have outPrice : Bootstrap.PriceCells a s u :=
    ⟨(fd _ (by simp [Bootstrap.argWrites]; omega)).trans stayed.child,(fd _ (by simp [Bootstrap.argWrites]; omega)).trans stayed.balance,
     (fd _ (by simp [Bootstrap.argWrites]; omega)).trans stayed.fee,(fd _ (by simp [Bootstrap.argWrites]; omega)).trans stayed.pitch⟩
  have outData : Packet.Stored u t (Report.prefixWords a b) := fun i hi =>
    (fd _ (by simp [Bootstrap.argWrites]; omega)).trans (prefixData i hi)
  have steps := put.seq (copy.seq (args.seq (Steps.skip w u)))
  have ticks : 117+((16+(8*(wordsB a.B).length+4)+(3+(8*(wordsV b.val).length+4)))+(14+0)) =
      158+8*(wordsB a.B).length+8*(wordsV b.val).length := by omega
  rw [ticks] at steps
  have fc' : SameOutside (footprint w) _ _ := fc.mono (by
    intro i hi
    simp only [Template.changes,Finset.mem_union,Finset.mem_Ico] at hi
    rcases hi with regs|⟨lo,hi⟩
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [Template.registers,show ctl=256 by rfl] at regs; omega))
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
  exact ⟨u,steps,(fp.mono (layout_frame high.le slots)).trans (fc'.trans (fd.mono (by
    intro j hj; exact Finset.mem_union_left _ (Finset.mem_range.mpr (by simp [Bootstrap.argWrites] at hj; omega))))),
    ⟨orig,outPrice,wkeep rfl wire_legal ready.original,wkeep rfl area_legal ready.allocated,outData,child,balance,amount⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Layout
