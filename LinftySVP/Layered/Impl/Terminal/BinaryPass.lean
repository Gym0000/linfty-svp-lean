import LinftySVP.Layered.Impl.Terminal.LayerPass

/-! One full binary table-build stage, including the register setup and
move to the next count/link rows. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Pass
open Algorithm Structured Kit Search PrefixRuntimeScheduler
open private Machine.layerCell Machine.nextLayer from LinftySVP.Layered.Impl.Terminal.Buckets

theorem binary_sum (f : ℕ → ℕ) {stride : ℕ} (pos : 0 < stride) (i : ℕ) :
    count f stride i = RuntimePrefix.coordinateValue 2 stride f i := by
  by_cases h : 0 < i/stride%2
  · have le := RuntimePrefix.stride_le_index 2 stride i h
    have q := Nat.div_eq_sub_div pos le
    have digit : (i-stride)/stride%2 = 0 := by omega
    rw [RuntimePrefix.coordinateValue_positive _ _ _ _ pos h,RuntimePrefix.coordinateValue_zero _ _ _ _ digit]
    simp only [count,Cell.value,ite_eq_left h]
  · rw [RuntimePrefix.coordinateValue_zero _ _ _ _ (by omega)]
    simp only [count,Cell.value,ite_eq_right h]

def startOps : Ops := [.mul 163 162 Machine.two,.const 165 0,.add 166 141 140,
  .mul 167 140 Machine.three,.add 167 157 167,Machine.mov 164 140]
def advanceOps : Ops := [.add 141 141 140,.mul 167 140 Machine.three,.add 157 157 167,Machine.mov 162 163]

structure Stage (m : Memory) (src links pitch stride : ℕ) : Prop where
  prevCounts : m 141 = src
  prevLinks : m 157 = links
  capacity : m 140 = pitch
  stepSize : m 162 = stride
  zero : m 240 = 0
  one : m 241 = 1
  two : m 242 = 2
  three : m 243 = 3

private def startSet : Finset ℕ := {163,164,165,166,167}
private def endSet : Finset ℕ := {141,157,162,167}
def writes (src links pitch : ℕ) := startSet ∪ changed (src+pitch) (links+3*pitch) pitch ∪ endSet

private def startTrace (src links pitch stride : ℕ) : List Merge.Words.Instruction :=
  [.mul 163 162 242 stride 2,.lit 165 0,.add 166 141 140 src pitch,
   .mul 167 140 243 pitch 3,.add 167 157 167 links (pitch*3),.add 164 140 240 pitch 0]
private def endTrace (src links pitch stride : ℕ) : List Merge.Words.Instruction :=
  [.add 141 141 140 src pitch,.mul 167 140 243 pitch 3,.add 157 157 167 links (pitch*3),.add 162 163 240 (2*stride) 0]

local macro "pass_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Merge.Words.valid,Merge.Words.replay,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,
    startTrace,endTrace,startSet,endSet,Nat.mul_comm 3,Nat.mul_comm 2, *] <;>
    (repeat' apply And.intro) <;> first | assumption | rfl | omega | skip))

private theorem start {w : Window} {m : Memory} {src links pitch stride : ℕ}
    (b : Bounds w src links pitch stride) (s : Stage m src links pitch stride) :
    let u := evalBlock startOps m
    Steps w (block startOps) m u 6 ∧ SameOutside startSet m u ∧
      Cell.Cursor u src links stride 0 (src+pitch) (links+3*pitch) ∧ u 164 = pitch := by
  obtain ⟨lo,pp,sp,align,sep,room⟩ := b
  have bound := Nat.le_of_dvd pp align
  obtain ⟨cs,ds,cap,step,z,o,t,th⟩ := s
  have ok : Merge.Words.valid w startSet (startTrace src links pitch stride) m := by pass_words
  obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w startOps m at safe
  change writesIn startSet startOps m at touch
  change evalBlock startOps m = Merge.Words.replay (startTrace src links pitch stride) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_⟩ <;> rw [eqn]
  · constructor <;> pass_words
  · pass_words

private theorem advance {w : Window} {m : Memory} {src links pitch stride : ℕ}
    (b : Bounds w src links pitch stride) (s : Stage m src links pitch stride)
    (dbl : m 163 = ((2*stride : ℕ) : ℤ)) :
    let u := evalBlock advanceOps m
    Steps w (block advanceOps) m u 4 ∧ SameOutside endSet m u ∧
      Stage u (src+pitch) (links+3*pitch) pitch (2*stride) := by
  obtain ⟨lo,pp,sp,align,sep,room⟩ := b
  have bound := Nat.le_of_dvd pp align
  obtain ⟨cs,ds,cap,step,z,o,t,th⟩ := s
  have ok : Merge.Words.valid w endSet (endTrace src links pitch stride) m := by pass_words
  obtain ⟨safe,touch,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w advanceOps m at safe
  change writesIn endSet advanceOps m at touch
  change evalBlock advanceOps m = Merge.Words.replay (endTrace src links pitch stride) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  constructor <;> rw [eqn] <;> pass_words

theorem nextLayer_path {w : Window} {m : Memory} {src links pitch stride : ℕ} (f : ℕ → ℕ)
    (bounds : Bounds w src links pitch stride) (s : Stage m src links pitch stride)
    (values : ∀ j < pitch, f j ≤ w.hi ∧ count f stride j ≤ w.hi)
    (stored : ∀ j < pitch, m (src+j) = (f j : ℤ)) :
    ∃ u k, Steps w Machine.nextLayer m u k ∧ k ≤ 31*pitch+13 ∧
      SameOutside (writes src links pitch) m u ∧ Stage u (src+pitch) (links+3*pitch) pitch (2*stride) ∧
      ∀ j < pitch, Wrote u f links (src+pitch) (links+3*pitch) stride j := by
  obtain ⟨init,ff,cur,guard⟩ := start bounds s
  have above := bounds.above
  have sep := bounds.separate
  have read (j : ℕ) (hj : j < pitch) := (ff (src+j) (by simp [startSet]; omega)).trans (stored j hj)
  obtain ⟨v,k,rows,cost,frame,outputs⟩ := rows_path f bounds values cur guard read
  have keep (j : ℕ) (lo : j ≤ 256) (notStart : j ∉ startSet) (notReg : j ∉ insert 164 Cell.regs) :
      v j = m j := (frame _ (Finset.notMem_union.mpr ⟨notReg,by simp only [Finset.mem_union,Finset.mem_Ico]; omega⟩)).trans (ff j notStart)
  have st : Stage v src links pitch stride :=
    ⟨(keep 141 (by decide) (by decide) (by decide)).trans s.prevCounts,
     (keep 157 (by decide) (by decide) (by decide)).trans s.prevLinks,
     (keep 140 (by decide) (by decide) (by decide)).trans s.capacity,
     (keep 162 (by decide) (by decide) (by decide)).trans s.stepSize,
     (keep 240 (by decide) (by decide) (by decide)).trans s.zero,
     (keep 241 (by decide) (by decide) (by decide)).trans s.one,
     (keep 242 (by decide) (by decide) (by decide)).trans s.two,
     (keep 243 (by decide) (by decide) (by decide)).trans s.three⟩
  have dbl : v 163 = ((2*stride : ℕ) : ℤ) := (frame _ (by simp [changed,Cell.regs,show ctl=256 by rfl]; omega)).trans cur.double
  obtain ⟨last,fr,next⟩ := advance bounds st dbl
  have high (j : ℕ) (lo : 256 < j) := fr j (by simp [endSet]; omega)
  refine ⟨_,6+(k+(4+0)),init.seq (rows.seq (last.seq (Steps.skip w _))),by omega,
    (ff.union_trans frame).union_trans fr,next,?_⟩
  intro j hj
  obtain ⟨val,c,left,right⟩ := outputs j hj
  exact ⟨(high _ (by omega)).trans val,(high _ (by omega)).trans c,
    (high _ (by omega)).trans left,(high _ (by omega)).trans right⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Pass
