import LinftySVP.Layered.Impl.Terminal.ReportRowsRaw

/-! A paid report keeps every parent slot outside the actual difference
registers and proposal slice. Its step bound uses only the input payload
width, so the proof also covers reductions without specifications. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Moments ReduceBasis Report
open private Report.append_stored from LinftySVP.Layered.Impl.Terminal.Report
open private Report.test_path from LinftySVP.Layered.Impl.Terminal.ReportEntry

def pairWrites (dst n : ℕ) := Report.headerWrites ∪ Difference.writes (dst+2*n) n

private theorem pair {a : Input} {w : Window} {m : Memory}
    {d : GridData a.n} {z xs ys initialBest} (best : Candidate a.B)
    (wide : (Request.terminal (a := a) d z xs ys initialBest).widthOK) (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys initialBest).payload)
    (input : Packet.Stored m w.ptr (((Request.terminal (a := a) d z xs ys initialBest).payload.length : ℤ) ::
      (Request.terminal (a := a) d z xs ys initialBest).payload))
    {s temp dst c : ℕ} (slots : Slots m s a.n (rowAddr (Packet.leftPtr w a.n) a.n i.val)
      (rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val) dst temp c)
    (front : Packet.Stored m temp (prefixWords a best))
    (spos : s = w.ptr+(Request.terminal (a := a) d z xs ys initialBest).payload.length+1)
    (span : s+Machine.fixedSlots ≤ temp) (layout : dst = temp+1+(wordsB a.B).length)
    (space : dst+2*a.n+2*a.n ≤ c) (cap : c ≤ w.hi) :
    let diff := (OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j
    let payload := (Request.update best diff).payload
    ∃ u k, Steps w Machine.reportPair m u k ∧ k ≤ (84+60*payloadBits a)*a.n+31 ∧
      SameOutside (pairWrites dst a.n) m u ∧ Packet.Stored u temp payload ∧
      u 7 = c ∧ u 16 = temp ∧ u 18 = payload.length ∧ u 3 = 1 ∧ u 25 = 0 := by
  intro diff payload
  have high := w.above
  have ending : Packet.bestPtr w a.n xs.length ys.length + 2*a.n = s := by
    rw [spos,payload_length]
    unfold Packet.bestPtr Packet.rightPtr Packet.leftPtr fixedWords dataWords
    ring
  have lo : 257 < s := by rw [spos]; omega
  have free : temp ≤ dst := by rw [layout]; omega
  have startL := Nat.mul_le_mul_right (2*a.n) i.isLt.le
  have startR := Nat.mul_le_mul_right (2*a.n) j.isLt.le
  change i.val*(2*a.n) ≤ xs.length*(2*a.n) at startL
  change j.val*(2*a.n) ≤ ys.length*(2*a.n) at startR
  rw [Nat.mul_comm xs.length] at startL
  rw [Nat.mul_comm ys.length] at startR
  have rows : rowAddr (Packet.leftPtr w a.n) a.n i.val ≤ w.hi ∧
      rowAddr (Packet.rightPtr w a.n xs.length) a.n j.val ≤ w.hi := by
    unfold Packet.bestPtr Packet.rightPtr at ending
    unfold rowAddr Packet.rightPtr
    omega
  obtain ⟨head,frame,cur,child,tmp,size,go,tag⟩ := header_path slots lo span free space cap rows
  let v := evalBlock Machine.reportOps m
  have upper (p : ℕ) (hp : 256 < p) : v p = m p := frame _ (by simp [headerWrites]; omega)
  have inp : Packet.Stored v w.ptr (((Request.terminal (a := a) d z xs ys initialBest).payload.length : ℤ)::
      (Request.terminal (a := a) d z xs ys initialBest).payload) := fun k hk => (upper _ (by omega)).trans (input k hk)
  obtain ⟨u,k,sub,charge,writes,value⟩ := difference_run i j wide sz inp (by omega) (by omega) cur
  have start : temp+(prefixWords a best).length = dst+2*a.n := by rw [layout,prefix_length,basis_length]; omega
  have len : payload.length = dst+2*a.n+2*a.n-temp := by
    change (prefixWords a best ++ wordsV diff).length = _
    rw [List.length_append,vector_length]; omega
  have pref : Packet.Stored u temp (prefixWords a best) := by
    intro t ht
    have outside : temp+t ∉ Difference.writes (dst+2*a.n) a.n :=
      Finset.notMem_union.mpr ⟨Difference.scratch_high (by omega),fun hin => by have := (Finset.mem_Ico.mp hin).1; omega⟩
    exact (writes _ outside).trans ((upper _ (by omega)).trans (front t ht))
  have keep (i : ℕ) (small : i < 256) (out : i ∉ Difference.scratch) : u i = v i :=
    writes i (Finset.notMem_union.mpr ⟨out,fun x => by have := (Finset.mem_Ico.mp x).1; omega⟩)
  have countReg : u 18 = payload.length := (keep 18 (by decide) (by decide)).trans (len ▸ size)
  exact ⟨u,28+k,head.seq sub,by omega,frame.union_trans writes,
    Report.append_stored pref (start.symm ▸ value),(keep 7 (by decide) (by decide)).trans child,
    (keep 16 (by decide) (by decide)).trans tmp,countReg,(keep 3 (by decide) (by decide)).trans go,
    (keep 25 (by decide) (by decide)).trans tag⟩

theorem paid_pair {a : Input} {w : Window} {m : Memory}
    {d : GridData a.n} {z xs ys initialBest} (best : Candidate a.B)
    (wide : (Request.terminal (a := a) d z xs ys initialBest).widthOK) (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID)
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
    ∃ u k, Steps w terminalReport m u k ∧ k ≤ (84+60*payloadBits a)*a.n+43 ∧
      SameOutside (pairWrites dst a.n) m u ∧ Packet.Stored u temp payload ∧
      u 7 = c ∧ u 16 = temp ∧ u 18 = payload.length ∧ u 3 = 1 ∧ u 25 = 0 := by
  intro diff payload
  have high := w.above
  change s+44 ≤ temp at span
  have lower : 257 < s := by rw [spos]; omega
  obtain ⟨start,frame,sp,on⟩ := Report.test_path base (Packet.head input) spos phase (by omega)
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
  obtain ⟨u,k,run,cost,same,packed,child,src,words,active,tag⟩ := pair best wide i j sz
    (fun k hk => (keep _ (by omega)).trans (input k hk)) st
    (fun k hk => (keep _ (by omega)).trans (front k hk)) spos span layout space cap
  have reg : ctl < w.hi := by change 256 < w.hi; omega
  have flag : bits (v 121) ≤ (w.env 0).width := on ▸ Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  have enter (other : Text) := Steps.ifTrue (r := (121 : Fin 256)) (b := other) (by change 0 < v 121; rw [on]; decide) reg flag run
  exact ⟨u,11+((1+k)+0),start.seq ((enter _).seq (Steps.skip w u)),by omega,
    (frame.mono Finset.subset_union_left).trans same,packed,child,src,words,active,tag⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
