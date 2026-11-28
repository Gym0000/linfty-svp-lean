import LinftySVP.Layered.Impl.Terminal.Program

/-! Produce the exact C2 packet from the parked original packet and the two
selected row addresses. All arithmetic, including denominator reduction, is
performed on this execution. The existing incumbent/template prefix is kept. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Report
open Algorithm Structured Model Kit Merge Moments

def prefixWords (a : Input) (best : Candidate a.B) := [1] ++ wordsB a.B ++ wordsV best.val

theorem prefix_length (a : Input) (best : Candidate a.B) :
    (prefixWords a best).length = 2+2*a.n*a.n+2*a.n := by
  simp [prefixWords,basis_length,vector_length]; omega

structure Slots (m : Memory) (s n lp rp best temp child : ℕ) : Prop where
  base : m Machine.spill.val = s
  left : m (s+Machine.Slot.leftPair) = lp
  right : m (s+Machine.Slot.rightPair) = rp
  incumbent : m (s+Machine.Slot.best) = best
  stride : m (s+Machine.Slot.stride) = ((2*n : ℕ) : ℤ)
  dimension : m (s+Machine.Slot.dim) = n
  template : m (s+Machine.Slot.template) = temp
  childPtr : m (s+Machine.Slot.child) = child

private def read (r : Machine.Reg) (s slot val : ℕ) : List Words.Instruction :=
  [.lit Machine.slotAddr slot,.add Machine.slotAddr Machine.spill Machine.slotAddr s slot,
   .load r Machine.slotAddr (s+slot) val]

private def headTrace (s n lp rp best temp child : ℕ) : List Words.Instruction :=
  read 100 s Machine.Slot.leftPair lp ++ read 101 s Machine.Slot.rightPair rp ++
  read 123 s Machine.Slot.best best ++ read 124 s Machine.Slot.stride (2*n) ++
  read 103 s Machine.Slot.dim n ++ read 16 s Machine.Slot.template temp ++ read 7 s Machine.Slot.child child ++
  [.add 102 123 124 best (2*n),.add 18 102 124 (best+2*n) (2*n),
   .sub 18 18 16 (best+2*n+2*n) temp,.lit 104 1,.lit 106 2,.lit 3 1,.lit 25 0]

def headerWrites : Finset ℕ := Finset.Ico 3 256

local macro "report_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [headTrace,read,Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,
    headerWrites,Machine.spill,Machine.slotAddr,Machine.Slot.leftPair,Machine.Slot.rightPair,Machine.Slot.best,
    Machine.Slot.stride,Machine.Slot.dim,Machine.Slot.template,Machine.Slot.child, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | assumption | rfl | omega) | skip))

theorem header_path {w : Window} {m : Memory} {s n lp rp best temp child : ℕ}
    (slots : Slots m s n lp rp best temp child) (lo : 257 < s) (span : s+Machine.fixedSlots ≤ temp)
    (inTemplate : temp ≤ best) (space : best+2*n+2*n ≤ child) (cap : child ≤ w.hi)
    (rows : lp ≤ w.hi ∧ rp ≤ w.hi) :
    let u := evalBlock Machine.reportOps m
    Steps w (block Machine.reportOps) m u 28 ∧ SameOutside headerWrites m u ∧
      Difference.Cursor u lp rp (best+2*n) n ∧ u 7 = child ∧ u 16 = temp ∧
      u 18 = ((best+2*n+2*n-temp : ℕ) : ℤ) ∧ u 3 = 1 ∧ u 25 = 0 := by
  obtain ⟨base,l,r,b,st,dim,t,c⟩ := slots
  simp only [Machine.Slot.leftPair,Machine.Slot.rightPair,Machine.Slot.best,Machine.Slot.stride,
    Machine.Slot.dim,Machine.Slot.template,Machine.Slot.child,Nat.add_zero] at l r b st dim t c
  change m 244 = s at base
  change s+44 ≤ temp at span
  have ok : Words.valid w headerWrites (headTrace s n lp rp best temp child) m := by
    report_words
  obtain ⟨safe,writes,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change safeBlock w Machine.reportOps m at safe
  change writesIn headerWrites Machine.reportOps m at writes
  change evalBlock Machine.reportOps m = Words.replay (headTrace s n lp rp best temp child) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_,?_,?_,?_,?_⟩ <;> rw [eqn]
  · constructor <;> report_words
  all_goals report_words

private theorem append_stored {m : Memory} {p : ℕ} {xs ys : List ℤ} (a : Packet.Stored m p xs)
    (b : Packet.Stored m (p+xs.length) ys) : Packet.Stored m p (xs++ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact a i h
  · rw [List.getElem_append_right (by omega)]
    convert b (i-xs.length) (by simp only [List.length_append] at hi; omega) using 2 <;> omega

theorem pair_path {r : Reduction} (spec : ReductionSpec r) {a : Input} {w : Window} {m : Memory}
    {d : GridData a.n} {z xs ys initialBest} (best : Candidate a.B)
    (reached : TerminalAt r a d z xs ys) (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID)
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
    ∃ u k, Steps w Machine.reportPair m u k ∧ k ≤ (84+60*rowBits a d)*a.n+31 ∧
      SameOutside (footprint w) m u ∧ Packet.Stored u temp payload ∧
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
  obtain ⟨u,k,sub,charge,writes,value⟩ := original_difference spec i j reached sz inp (by omega) (by omega) cur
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
  have hs : headerWrites ⊆ footprint w := fun i h =>
    Finset.mem_union_left _ (Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans (by decide)))
  have ws : Difference.writes (dst+2*a.n) a.n ⊆ footprint w := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · have bound : i ≤ 256 := by by_contra! no; exact Difference.scratch_high no h
      exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (by obtain ⟨l,r⟩ := Finset.mem_Ico.mp h; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  exact ⟨u,28+k,head.seq sub,by omega,(frame.mono hs).trans (writes.mono ws),
    append_stored pref (start.symm ▸ value),(keep 7 (by decide) (by decide)).trans child,
    (keep 16 (by decide) (by decide)).trans tmp,countReg,(keep 3 (by decide) (by decide)).trans go,
    (keep 25 (by decide) (by decide)).trans tag⟩

end LinftySVP.Layered.Main.Impl.Terminal.Report
