import LinftySVP.Layered.Impl.Terminal.Report

/-! The actual terminalReport part on a paid report iteration. The spill
base and phase are recovered even when the callee changed every scratch register. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Report
open Algorithm Structured Model Kit Merge Moments

def testOps : Ops := Machine.restore ++ Machine.loadSlot 120 Machine.Slot.phase ++ [.sub 121 120 Machine.one]

private def recordTrace (w : Window) (len s : ℕ) : List Words.Instruction :=
  [.lit 240 0,.lit 241 1,.lit 242 2,.lit 243 3,.load 244 0 w.ptr len,
   .add 244 0 244 w.ptr len,.add 244 244 241 (w.ptr+len) 1,
   .lit 245 4,.add 245 244 245 s 4,.load 120 245 (s+4) 2,.sub 121 120 241 2 1]

private theorem test_path {w : Window} {m : Memory} {len s : ℕ} (base : m 0 = w.ptr)
    (size : m w.ptr = (len : ℤ)) (atSpill : s = w.ptr+len+1)
    (phase : m (s+4) = 2) (room : s+4 < w.hi) :
    let v := evalBlock testOps m
    Steps w (block testOps) m v 11 ∧ SameOutside headerWrites m v ∧ v 244 = s ∧ v 121 = 1 := by
  have high := w.above
  have ok : Words.valid w headerWrites (recordTrace w len s) m := by
    simp [recordTrace,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,headerWrites,atSpill,base,size] at *
    (repeat' apply And.intro) <;> omega
  obtain ⟨safe,touch,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change safeBlock w testOps m at safe
  change writesIn headerWrites testOps m at touch
  change evalBlock testOps m = Words.replay (recordTrace w len s) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;> rw [eqn] <;>
    simp [recordTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,atSpill]

theorem paid_path {r : Reduction} (spec : ReductionSpec r) {a : Input} {w : Window} {m : Memory}
    {d : GridData a.n} {z xs ys initialBest} (best : Candidate a.B)
    (reached : TerminalAt r a d z xs ys) (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys initialBest).payload)
    (input : Packet.Stored m w.ptr (((Request.terminal (a := a) d z xs ys initialBest).payload.length : ℤ) ::
      (Request.terminal (a := a) d z xs ys initialBest).payload)) {s temp dst c : ℕ}
    (base : m 0 = w.ptr) (phase : m (s+Machine.Slot.phase) = 2)
    (slots : Slots (m.update Machine.spill.val s) s a.n (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst temp c)
    (front : Packet.Stored m temp (prefixWords a best))
    (spos : s = w.ptr+(Request.terminal (a := a) d z xs ys initialBest).payload.length+1)
    (span : s+Machine.fixedSlots ≤ temp) (layout : dst = temp+1+(wordsB a.B).length)
    (space : dst+2*a.n+2*a.n ≤ c) (cap : c ≤ w.hi) :
    let diff := (OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j
    let payload := (Request.update best diff).payload
    ∃ u k, Steps w terminalReport m u k ∧ k ≤ (84+60*rowBits a d)*a.n+43 ∧
      SameOutside (footprint w) m u ∧ Packet.Stored u temp payload ∧
      u 7 = c ∧ u 16 = temp ∧ u 18 = payload.length ∧ u 3 = 1 ∧ u 25 = 0 := by
  intro diff payload
  have high := w.above
  change s+44 ≤ temp at span
  have lower : 257 < s := by rw [spos]; omega
  obtain ⟨start,frame,sp,on⟩ := test_path base (Packet.head input) spos phase (by omega)
  let v := evalBlock testOps m
  have keep (p : ℕ) (hp : 256 < p) : v p = m p := frame p (by simp [headerWrites]; omega)
  have restored (p : ℕ) (hp : 256 < p) : v p = (m.update 244 s) p := by
    rw [keep p hp]; simp [Finsupp.update_apply,show p ≠ 244 by omega]
  have st : Slots v s a.n (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst temp c :=
    ⟨sp,(restored _ (by omega)).trans slots.left,(restored _ (by omega)).trans slots.right,
      (restored _ (by omega)).trans slots.incumbent,(restored _ (by omega)).trans slots.stride,
      (restored _ (by omega)).trans slots.dimension,(restored _ (by omega)).trans slots.template,
      (restored _ (by omega)).trans slots.childPtr⟩
  obtain ⟨u,k,run,cost,same,packed,child,src,words,active,tag⟩ := pair_path spec best reached i j sz
    (fun k hk => (keep _ (by omega)).trans (input k hk)) st
    (fun k hk => (keep _ (by omega)).trans (front k hk)) spos span layout space cap
  have reg : ctl < w.hi := by change 256 < w.hi; omega
  have flag : bits (v 121) ≤ (w.env 0).width := on ▸ Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  have enter (other : Text) := Steps.ifTrue (r := (121 : Fin 256)) (b := other) (by change 0 < v 121; rw [on]; decide) reg flag run
  have hs : headerWrites ⊆ footprint w := fun p hp =>
    Finset.mem_union_left _ (Finset.mem_range.mpr ((Finset.mem_Ico.mp hp).2.trans (by decide)))
  exact ⟨u,11+((1+k)+0),start.seq ((enter _).seq (Steps.skip w u)),by omega,
    (frame.mono hs).trans same,packed,child,src,words,active,tag⟩

end LinftySVP.Layered.Main.Impl.Terminal.Report
