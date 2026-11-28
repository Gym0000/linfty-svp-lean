import LinftySVP.Layered.Impl.Merge.Seek
import LinftySVP.Layered.Impl.Merge.Sequence

/-! All branches of mergeNext. The two row transitions expose the actual
memory passed to seek, then attach its charged trace and the compiled transfers. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Next
open Algorithm Structured Model Kit
open Machine (Reg)

abbrev head : Ops := [.sub 24 12 66,.const 4 0,.const 5 0]
abbrev count : Ops := [.add 69 69 13,.sub 24 68 69]
abbrev advance : Ops := [.add 55 55 41,.sub 56 56 13]
abbrev setup := Machine.chain [Machine.set 65 0,Machine.seek]
abbrev nextRow := Machine.chain [block advance,Machine.seek]
abbrev reports := Machine.chain [block count,.ifPos 24 (Machine.set 4 1) nextRow]
abbrev route := Named.Stmt.ifPos (65:Reg) setup reports

private theorem head_run {w : Window} (m : Memory) (status : ℤ) (raw : m 66 = status) (zero : m 12 = 0)
    (room : 256 < w.hi) (width : bits status ≤ (w.env 0).width) :
    let u := evalBlock head m
    Steps w (block head) m u 3 ∧ SameOutside ({4,5,24}:Finset ℕ) m u ∧ u 4 = 0 ∧ u 5 = 0 ∧ u 24 = -status := by
  have safe : safeBlock w head m := by simp [head,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
    memoryAddresses,operands,Finsupp.update_apply,raw,zero,width,show bits (0:ℤ)=0 from rfl]; omega
  exact ⟨Steps.block _ safe,evalBlock_frame (by simp [head,writesIn,Named.Op.lower,bank,Op.writeAddress]),
    by simp [head,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,raw,zero]⟩

theorem stop {w : Window} (m : Memory) (status : ℤ) (raw : m 66 = status) (zero : m 12 = 0)
    (negative : status < 0) (room : 256 < w.hi) (width : bits status ≤ (w.env 0).width) :
    let u := evalBlock head m
    Steps w Machine.next m u 4 ∧ SameOutside ({4,5,24}:Finset ℕ) m u ∧ u 4 = 0 ∧ u 5 = 0 := by
  obtain ⟨p,f,z,off,v⟩ := head_run m status raw zero room width
  let u := evalBlock head m
  have branch := Steps.ifTrue (r := (24:Reg)) (b := route) (m := u) (by change 0 < u 24; rw [v]; omega)
    room (v ▸ (by simpa [bits,FasterSVP.RAM.bits] using width)) (Steps.skip w u)
  exact ⟨p.seq (branch.seq (Steps.skip w u)),f,z,off⟩

private theorem set_run {w : Window} (m : Memory) (r : Reg) (z : ℤ) (fit : bits z ≤ (w.env 0).width)
    (room : 256 < w.hi) : Steps w (Machine.set r z) m (m.update r.val z) 1 := by
  have low := r.isLt.trans room
  simpa [Machine.set,Named.Op.lower,bank,Op.eval] using Steps.atom (w := w) (m := m) (.const r z)
    (by simp [Named.Op.lower]) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,low,fit])

/-- The first iteration switches off the setup phase, zeros both control flags,
then resumes the search in the original left occurrence. -/
theorem setup_path {w : Window} (m : Memory) (status : m 66 = 0) (zero : m 12 = 0) (phase : m 65 = 1)
    (room : 256 < w.hi) :
    let v := (evalBlock head m).update 65 0
    SameOutside ({4,5,24,65}:Finset ℕ) m v ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 65 = 0 ∧
    ∀ z k, Steps w Machine.seek v z k → Steps w Machine.next m (z.update ctl 1) (k+8) := by
  obtain ⟨p,f,a,b,g⟩ := head_run m 0 status zero room (Nat.zero_le _)
  let u := evalBlock head m
  have flag : u 65 = 1 := (f 65 (by decide)).trans phase
  refine ⟨(f.mono (by decide)).update (a := 65) (by decide) _,by simpa [Finsupp.update_apply] using a,
    by simpa [Finsupp.update_apply] using b,by simp,?_⟩
  intro z k seek
  have yes := Steps.ifTrue (r := (65:Reg)) (b := reports) (m := u) (by change 0 < u 65; omega) room
    (flag ▸ Rank.address_word w (by omega : 1 ≤ w.hi)) ((set_run u 65 0 (Nat.zero_le _) room).seq (seek.seq (Steps.skip w _)))
  have no := Steps.ifFalse (r := (24:Reg)) (a := .skip) (m := u) (by change ¬ 0 < u 24; rw [g]; simp)
    room (by change bits (u 24) ≤ _; rw [g]; exact Nat.zero_le _) yes
  rw [show k+8 = 3+(1+(1+(1+(k+0)))+2+0) by omega]
  exact p.seq (no.seq (Steps.skip w _))

private theorem count_run {w : Window} (m : Memory) (rank count' : ℕ) (rankR : m 69 = rank)
    (countR : m 68 = count') (one : m 13 = 1) (lt : rank < count') (fit : count' ≤ w.hi)
    (room : 256 < w.hi) :
    let v := evalBlock count m
    Steps w (block count) m v 2 ∧ SameOutside ({24,69}:Finset ℕ) m v ∧ v 69 = (rank+1 : ℕ) ∧
      v 24 = (count'-(rank+1) : ℕ) := by
  let tr : List Words.Instruction := [.add 69 69 13 rank 1,.sub 24 68 69 count' (rank+1)]
  have ok : Words.valid w {24,69} tr m := by simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,
    Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,one,rankR,countR] <;> omega
  obtain ⟨safe,f,e⟩ := Words.trace room ok
  change evalBlock count m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame f,by rw [e]; simp [tr,Words.replay,Words.Instruction.put,
    Words.Instruction.value,Words.Instruction.dest,Finsupp.update_apply]⟩

/-- If the next rank stays below this row's count, no further table word
or occurrence is read until the next work reservation. -/
theorem same_row {w : Window} (m : Memory) (rank reportsN : ℕ) (status : m 66 = 0) (zero : m 12 = 0)
    (one : m 13 = 1) (phase : m 65 = 0) (rankR : m 69 = rank) (countR : m 68 = reportsN)
    (more : rank+1 < reportsN) (fit : reportsN ≤ w.hi) (room : 256 < w.hi) :
    ∃ z, Steps w Machine.next m z 13 ∧ SameOutside ({4,5,24,69,ctl}:Finset ℕ) m z ∧
      z 4 = 1 ∧ z 5 = 0 ∧ z 69 = (rank+1 : ℕ) := by
  obtain ⟨first,f,_,five,status'⟩ := head_run m 0 status zero room (Nat.zero_le _)
  let u := evalBlock head m
  have phase' : u 65 = 0 := (f 65 (by decide)).trans phase
  obtain ⟨inc,g,r,rem⟩ := count_run u rank reportsN ((f 69 (by decide)).trans rankR) ((f 68 (by decide)).trans countR)
    ((f 13 (by decide)).trans one) (by omega) fit room
  let v := evalBlock count u
  have wb : bits (v 24) ≤ (w.env 0).width := rem ▸ Rank.address_word w ((Nat.sub_le ..).trans fit)
  have on := Steps.ifTrue (r := (24:Reg)) (b := nextRow) (m := v) (by change 0 < v 24; rw [rem]; omega)
    room wb (set_run v 4 1 (Rank.address_word w (by omega : 1 ≤ w.hi)) room)
  have done := Steps.ifFalse (r := (65:Reg)) (a := setup) (m := u) (by change ¬ 0 < u 65; omega)
    room (phase' ▸ Nat.zero_le _) (inc.seq (on.seq (Steps.skip w _)))
  have final := Steps.ifFalse (r := (24:Reg)) (a := .skip) (m := u) (by change ¬ 0 < u 24; rw [status']; simp)
    room (by change bits (u 24) ≤ _; rw [status']; exact Nat.zero_le _) done
  have all := first.seq (final.seq (Steps.skip w _))
  have small : SameOutside ({4,5,24,69,ctl}:Finset ℕ) m v := (f.mono (by decide)).trans (g.mono (by decide))
  refine ⟨_,all,((small.update (a := 4) (by decide) _).update (a := ctl) (by decide) _).update (a := ctl) (by decide) _,?_⟩
  have v5 : v 5 = 0 := (g 5 (by decide)).trans five
  have vr : v 69 = (rank+1:ℕ) := r
  simp [Finsupp.update_apply,show ctl=256 from rfl,v5,vr]

private theorem advance_run {w : Window} (m : Memory) (p stride len : ℕ) (ptr : m 55 = p)
    (size : m 41 = stride) (left : m 56 = (len+1 : ℕ)) (one : m 13 = 1) (fit : p+stride ≤ w.hi)
    (bound : len+1 ≤ w.hi) (room : 256 < w.hi) :
    let z := evalBlock advance m
    Steps w (block advance) m z 2 ∧ SameOutside ({55,56}:Finset ℕ) m z ∧
      z 55 = (p+stride : ℕ) ∧ z 56 = len := by
  let tr : List Words.Instruction := [.add 55 55 41 p stride,.sub 56 56 13 (len+1) 1]
  have ok : Words.valid w {55,56} tr m := by simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,
    Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,ptr,size,left,one] <;> omega
  obtain ⟨safe,f,e⟩ := Words.trace room ok
  change evalBlock advance m = _ at e
  exact ⟨Steps.block _ safe,evalBlock_frame f,by rw [e]; simp [tr,Words.replay,Words.Instruction.put,
    Words.Instruction.value,Words.Instruction.dest,Finsupp.update_apply]⟩

theorem row_end {w : Window} (m : Memory) (rank p stride len : ℕ) (status : m 66 = 0) (zero : m 12 = 0)
    (one : m 13 = 1) (phase : m 65 = 0) (rankR : m 69 = rank) (countR : m 68 = (rank+1 : ℕ))
    (left : m 56 = (len+1 : ℕ)) (lp : m 55 = p) (rs : m 41 = stride)
    (within : rank+1 ≤ w.hi) (bound : len+1 ≤ w.hi) (fit : p+stride ≤ w.hi) (room : 256 < w.hi) :
    let u := evalBlock advance (evalBlock count (evalBlock head m))
    SameOutside ({4,5,24,69,55,56}:Finset ℕ) m u ∧ u 55 = (p+stride : ℕ) ∧ u 56 = len ∧ u 5 = 0 ∧
      ∀ z k, Steps w Machine.seek u z k →
        Steps w Machine.next m (((z.update ctl 1).update ctl 1).update ctl 1) (k+16) := by
  let t := evalBlock head m
  obtain ⟨first,f,_,tf,tt⟩ := head_run m 0 status zero room (Nat.zero_le _)
  have phase' : t 65 = 0 := (f 65 (by decide)).trans phase
  obtain ⟨mid,g,_,gate⟩ := count_run (w := w) t rank (rank+1) ((f 69 (by decide)).trans rankR)
    ((f 68 (by decide)).trans countR) ((f 13 (by decide)).trans one) (by omega) within room
  let v := evalBlock count t
  have old : v 24 = 0 := by simpa using gate
  have below := (f.mono (show {4,5,24} ⊆ ({4,5,24,69}:Finset ℕ) by decide)).trans (g.mono (by decide))
  obtain ⟨step,h,up,ul⟩ := advance_run (w := w) v p stride len ((below 55 (by decide)).trans lp) ((below 41 (by decide)).trans rs)
    ((below 56 (by decide)).trans left) ((below 13 (by decide)).trans one) fit bound room
  refine ⟨(below.mono (by decide)).trans (h.mono (by decide)),up,ul,(h 5 (by decide)).trans ((g 5 (by decide)).trans tf),?_⟩
  intro z k seek
  have start := Steps.ifFalse (r := (24:Reg)) (a := Machine.set 4 1) (m := v) (by change ¬ 0 < v 24; omega)
    room (old ▸ Nat.zero_le _) (step.seq (seek.seq (Steps.skip w _)))
  have report := Steps.ifFalse (r := (65:Reg)) (a := setup) (m := t) (by change ¬ 0 < t 65; omega)
    room (phase' ▸ Nat.zero_le _) (mid.seq (start.seq (Steps.skip w _)))
  have endRun := Steps.ifFalse (r := (24:Reg)) (a := .skip) (m := t) (by change ¬ 0 < t 24; rw [tt]; simp) room
    (by change bits (t 24) ≤ _; rw [tt]; exact Nat.zero_le _) report
  convert (first.seq (endRun.seq (Steps.skip w _))) using 1 <;> first | rfl | omega

end LinftySVP.Layered.Main.Impl.Merge.Next
