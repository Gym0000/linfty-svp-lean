import LinftySVP.Layered.Impl.Terminal.BucketRanks
import LinftySVP.Layered.Impl.Terminal.Buckets

/-! Scatter one original right occurrence. The source record carries its
combined ID; the key is read at that ID, before updating exactly two cells. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Stable
open Algorithm Structured Kit

structure Arena (w : Window) (N C start len : ℕ) where
  records : ℕ
  masks : ℕ
  offsets : ℕ
  ids : ℕ
  leftSize : ℕ
  recordsHigh : 257 < records
  recordEnd : records+2*(start+len) ≤ masks
  maskEnd : masks+leftSize+N ≤ offsets
  offsetEnd : offsets+C ≤ ids
  idsEnd : ids+len ≤ w.hi

def scatterOps : Ops := [.sub 144 144 Machine.one] ++ Machine.idAt 148 146 144 ++
  [.add 149 147 148,.load 149 149,.add 149 151 149,.load 150 149,.sub 150 150 Machine.one,.store 149 150,
   .add 150 156 150,.sub 148 148 155,.store 150 148]
def scatterRegs : Finset ℕ := {144,148,149,150,235}

structure Registers {w N C start len} (a : Arena w N C start len) (m : Memory) : Prop where
  records : m 146 = a.records
  masks : m 147 = a.masks
  offsets : m 151 = a.offsets
  left : m 155 = a.leftSize
  ids : m 156 = a.ids
  one : m 241 = 1
  two : m 242 = 2

def recordCell {w N C start len} (a : Arena w N C start len) (i : ℕ) :=
  a.records+(start+i)*2+1

def maskCell {w N C start len} (a : Arena w N C start len) (id : Fin N) :=
  a.masks+(a.leftSize+id.val)

private def trace {w N C s n} (a : Arena w N C s n) (i slot : ℕ) (id : Fin N) (key : Fin C) : List Merge.Words.Instruction :=
  let idx := s+i
  let code := a.leftSize+id.val
  let ptr := a.records+idx*2
  [.sub 144 144 241 (idx+1) 1,.mul 235 144 242 idx 2,.add 235 146 235 a.records (idx*2),
   .add 235 235 241 ptr 1,.load 148 235 (ptr+1) code,.add 149 147 148 a.masks code,
   .load 149 149 (a.masks+code) key.val,.add 149 151 149 a.offsets key.val,
   .load 150 149 (a.offsets+key.val) (slot+1),.sub 150 150 241 (slot+1) 1,
   .store 149 150 (a.offsets+key.val) slot,.add 150 156 150 a.ids slot,
   .sub 148 148 155 code a.leftSize,.store 150 148 (a.ids+slot) id.val]

local macro "scatter_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [trace,Merge.Words.valid,Merge.Words.replay,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,
    scatterRegs, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

theorem scatter_cell {w : Window} {N C s n i slot : ℕ} (a : Arena w N C s n) {m : Memory}
    (r : Registers a m) (id : Fin N) (key : Fin C) (ix : i < n) (free : slot < n)
    (cur : m 144 = ((s+i+1 : ℕ) : ℤ)) (source : m (recordCell a i) = ((a.leftSize+id.val : ℕ) : ℤ))
    (mask : m (maskCell a id) = key.val) (endPtr : m (a.offsets+key.val) = ((slot+1 : ℕ) : ℤ)) :
    let u := evalBlock scatterOps m
    Steps w (block scatterOps) m u 14 ∧ SameOutside (scatterRegs ∪ {a.offsets+key.val,a.ids+slot}) m u ∧
      u 144 = ((s+i : ℕ) : ℤ) ∧ u (a.offsets+key.val) = slot ∧ u (a.ids+slot) = id.val := by
  have lo := a.recordsHigh
  have mid := a.recordEnd
  have maskEnd := a.maskEnd
  have offEnd := a.offsetEnd
  have cap := a.idsEnd
  have keyLt := key.isLt
  have idLt := id.isLt
  have addr : recordCell a i = a.records+(s+i)*2+1 := rfl
  have keyAddr : maskCell a id = a.masks+(a.leftSize+id.val) := rfl
  rw [addr] at source
  rw [keyAddr] at mask
  obtain ⟨records,masks,offsets,left,ids,one,two⟩ := r
  have ok : Merge.Words.valid w (scatterRegs ∪ {a.offsets+key.val,a.ids+slot}) (trace a i slot id key) m := by
    scatter_trace
  obtain ⟨safe,touched,replay⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change safeBlock w scatterOps m at safe
  change writesIn (scatterRegs ∪ {a.offsets+key.val,a.ids+slot}) scatterOps m at touched
  change evalBlock scatterOps m = Merge.Words.replay (trace a i slot id key) m at replay
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,?_,?_⟩ <;> rw [replay] <;> scatter_trace

end LinftySVP.Layered.Main.Impl.Terminal.Stable
