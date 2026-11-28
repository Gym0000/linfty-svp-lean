import LinftySVP.Layered.Impl.Build.Layout
import LinftySVP.Layered.Impl.Merge.Words
import LinftySVP.Layered.Impl.Leaf.Copy

/-! All three build ports marshal contiguous words from the selected live page.
The staged subpacket is disjoint from the entire DFS stack and the parent payload. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open Merge.Words

private def setup : Ops := [.const 10 1,.load 11 0,.add 11 0 11,.add 11 11 10,.load 12 11,
  .const 13 2,.add 13 11 13,.load 7 13,.const 13 10,.add 13 12 13,.load 16 13,
  .add 13 13 10,.load 18 13,.add 17 7 10,.const 8 0,.add 24 18 8]

private def sealOps : Ops := [.store 7 24,.const 10 1,.add 11 7 10,.add 11 11 24,.store 1 11]

def preparePacket : Text := .seq (block setup) (.seq Leaf.Copy.code (block sealOps))
def offsetPrepare := preparePacket
def leafPrepare := preparePacket
def mergePrepare := preparePacket

structure WirePage (x : Ctx) (i src : ℕ) (words : List ℤ) (m : Memory) : Prop where
  base : m 0 = x.w.ptr
  brkReg : m 1 = 257
  top : m 2 = x.w.hi
  head : m x.w.ptr = x.payload.length
  payload : Stored m (x.w.ptr+1) x.payload
  active : m x.base = x.slot i
  child : m (x.base+2) = x.child.ptr
  source : m (x.slot i+10) = src
  length : m (x.slot i+11) = words.length
  link : m (x.child.ptr-1) = x.w.ptr
  data : Stored m src words

private def bankSet : Finset ℕ := Finset.Ico 3 257
private def writes (c n : ℕ) := bankSet ∪ {257} ∪ Finset.Ico c (c+1+n)

local macro "wire_trace" : tactic => `(tactic|
  simp (disch := omega) [Merge.Words.valid,replay,Instruction.legal,Instruction.put,Instruction.value,
    Instruction.dest,Finsupp.update_apply,bankSet, *] <;> (repeat' apply And.intro) <;> omega)

private theorem setup_path {w : Window} {m : Memory} (len fp cp src count : ℕ)
    (base : m 0 = w.ptr) (head : m w.ptr = len) (active : m (w.ptr+len+1) = fp)
    (child : m (w.ptr+len+1+2) = cp) (source : m (fp+10) = src) (size : m (fp+11) = count)
    (lo : w.ptr+len+1 ≤ fp) (area : fp+11 < cp) (sourceBound : src ≤ cp) (cap : cp+count+1 ≤ w.hi) :
    let z := evalBlock setup m
    Steps w (block setup) m z 16 ∧ SameOutside bankSet m z ∧
      Leaf.Copy.Cursor z src (cp+1) count ∧ z 7 = cp ∧ z 8 = 0 ∧ z 24 = count := by
  have above := w.above
  let b := w.ptr+len+1
  let tr : List Instruction := [.lit 10 1,.load 11 0 w.ptr len,.add 11 0 11 w.ptr len,
    .add 11 11 10 (w.ptr+len) 1,.load 12 11 b fp,.lit 13 2,.add 13 11 13 b 2,
    .load 7 13 (b+2) cp,.lit 13 10,.add 13 12 13 fp 10,.load 16 13 (fp+10) src,
    .add 13 13 10 (fp+10) 1,.load 18 13 (fp+11) count,.add 17 7 10 cp 1,.lit 8 0,.add 24 18 8 count 0]
  have legal : Merge.Words.valid w bankSet tr m := by dsimp only [tr,b]; wire_trace
  obtain ⟨safe,frame,eqn⟩ := Merge.Words.trace (by (change 256 < _; omega)) legal
  change evalBlock setup m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  rw [eqn]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> simp [tr,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply]

private theorem seal_path {w : Window} {m : Memory} (cp n : ℕ)
    (current : m 7 = cp) (count : m 24 = n) (breakReg : m 1 = 257)
    (above : 257 < cp) (room : cp+n+1 ≤ w.hi) :
    let z := evalBlock sealOps m
    Steps w (block sealOps) m z 5 ∧ SameOutside ({10,11,257,cp} : Finset ℕ) m z ∧
      z cp = n ∧ z 257 = (cp+n+1 : ℕ) := by
  let touched : Finset ℕ := {10,11,257,cp}
  let tr : List Instruction := [.store 7 24 cp n,.lit 10 1,.add 11 7 10 cp 1,
    .add 11 11 24 (cp+1) n,.store 1 11 257 (cp+1+n)]
  have legal : Merge.Words.valid w touched tr m := by dsimp only [tr,touched]; wire_trace
  have high : ctl < w.hi := by change 256 < _; omega
  obtain ⟨safe,frame,eqn⟩ := Merge.Words.trace high legal
  change evalBlock sealOps m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  rw [eqn]; simp (disch := omega) [tr,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply] <;> omega

private theorem marshal {w childWindow : Window} {m : Memory} (fp src : ℕ) (parent words : List ℤ)
    (base : m 0 = w.ptr) (head : m w.ptr = parent.length) (bkReg : m 1 = 257) (top : m 2 = w.hi)
    (payload : Stored m (w.ptr+1) parent) (active : m (w.ptr+parent.length+1) = fp)
    (child : m (w.ptr+parent.length+1+2) = childWindow.ptr) (source : m (fp+10) = src)
    (size : m (fp+11) = words.length) (stored : Stored m src words)
    (link : m (childWindow.ptr-1) = w.ptr)
    (blo : w.ptr+parent.length+1 ≤ fp) (fp' : fp+11 < childWindow.ptr)
    (low : w.ptr ≤ src) (before : src+words.length ≤ childWindow.ptr-1)
    (fit : childWindow.ptr+words.length+1 ≤ w.hi)
    (width : ∀ z ∈ words, bits z ≤ (w.env 0).width) :
    ∃ z, Steps w preparePacket m z (8*words.length+25) ∧
      SameOutside (footprint w) m z ∧
      (∀ a, w.ptr ≤ a → a < childWindow.ptr → z a = m a) ∧
      StagedAt w childWindow parent words z := by
  let c := childWindow.ptr
  let len := words.length
  have above := w.above
  have clow : 257 < c := childWindow.above
  have hi : c+len+1 ≤ w.hi := fit
  obtain ⟨start,frame,cur,r7,r8,r24⟩ := setup_path parent.length (fp) c src len
    base head active child source size blo fp' (by omega) hi
  let u := evalBlock setup m
  have data : Stored u src words := stored.keep (by
    intro a lo _; exact frame a (by simp [bankSet]; omega))
  obtain ⟨v,copy,copyFrame,copied⟩ := Leaf.Copy.path (w := w)
    (by omega : 257 < src) (by omega : 257 < c+1)
    (by omega) (by omega)
    (Or.inr (by omega)) cur data width
  have copyLow (r : ℕ) (hr : r < 16 ∨ 20 < r ∧ r < 256) : v r = u r :=
    copyFrame r (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_Ico]; omega)
  have bk : v 1 = 257 := (copyLow 1 (Or.inl (by decide))).trans
    ((frame 1 (by simp [bankSet])).trans bkReg)
  obtain ⟨endRun,final,wrote,br⟩ := seal_path c len
    ((copyLow 7 (Or.inl (by decide))).trans r7) ((copyLow 24 (Or.inr (by decide))).trans r24) bk clow hi
  let z := evalBlock sealOps v
  have all : SameOutside (writes c len) m z := by
    apply (frame.mono (by intro a ha; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))).trans
    apply (copyFrame.mono ?_).trans (final.mono ?_)
    · intro a ha
      simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,bankSet,writes,Finset.mem_union,
        Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
      omega
    · intro a ha
      simp only [writes,bankSet,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
      omega
  have below (a) (lo : w.ptr ≤ a) (lt : a < c) : z a = m a :=
    all a (by simp [writes,bankSet,Finset.mem_Ico]; omega)
  have baseReg (r) (hr : r ≤ 2) : z r = m r :=
    all r (by simp [writes,bankSet,Finset.mem_Ico]; omega)
  have reg (r) (hr : r = 7 ∨ r = 8) : z r = u r :=
    (final r (by simp; omega)).trans (copyLow r (Or.inl (by omega)))
  refine ⟨z,?_,all.mono ?_,below,⟨(baseReg 0 (by decide)).trans base,
    (baseReg 1 (by decide)).trans bkReg,(baseReg 2 (by decide)).trans top,
    (reg 7 (Or.inl rfl)).trans r7,(reg 8 (Or.inr rfl)).trans r8,br,wrote,?_,?_,?_,?_⟩⟩
  · rw [show 8*words.length+25 = 16+(8*words.length+4+5) by omega]
    exact start.seq (copy.seq endRun)
  · intro a ha
    simp only [writes,bankSet,footprint,Finset.mem_Ico,Finset.mem_range,Finset.mem_singleton,Finset.mem_union] at ha ⊢
    omega
  · intro j hj
    exact (final _ (by simp; omega)).trans (copied j hj)
  · exact (below _ le_rfl (by omega)).trans head
  · intro j hj
    exact (below _ (by omega) (by omega)).trans (payload j hj)
  · exact (below _ (by omega) (by omega)).trans link

theorem prepare_path {x : Ctx} {m : Memory} {i src : ℕ} {words : List ℤ}
    (wire : WirePage x i src words m) (live : i ≤ x.k.val)
    (low : x.w.ptr ≤ src) (before : src+words.length ≤ x.child.ptr-1)
    (fit : x.child.ptr+words.length+1 ≤ x.w.hi) (width : WordBound x.a words) :
    ∃ z, Steps x.w preparePacket m z (8*words.length+25) ∧
      SameOutside (footprint x.w) m z ∧
      (∀ a, x.w.ptr ≤ a → a < x.child.ptr → z a = m a) ∧
      StagedAt x.w x.child x.payload words z := by
  have room := x.scalar_room live
  exact marshal (x.slot i) src x.payload words wire.base wire.head wire.brkReg wire.top wire.payload
    wire.active wire.child wire.source wire.length wire.data wire.link (Nat.le_add_right ..) (by omega)
    low before fit (fun z hz => (width z hz).trans ((payload_fits_word x.a).trans
      (x.fits.2.trans (by simp [Window.env]; omega))))

end LinftySVP.Layered.Main.Impl.Build
