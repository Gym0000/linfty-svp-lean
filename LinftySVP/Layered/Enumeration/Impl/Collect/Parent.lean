import LinftySVP.Layered.Enumeration.Impl.Collect.CandidateRow
import LinftySVP.Layered.Enumeration.Impl.Collect.Publish

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def parentRegisters : Finset ℕ := Finset.Ico 4 8 ∪ Finset.Ico 110 117 ∪ {141,142}

def payloadEnd (w : Window) (xs : List ℤ) := w.ptr+xs.length+1

structure ParentRegisters (p : Prices) (a : Input) (w : Window)
    (xs : List ℤ) (m : Memory) : Prop where
  one : m 4 = 1
  zero : m 5 = 0
  two : m 6 = 2
  dim : m 7 = a.n
  endAt : m 110 = payloadEnd w xs
  handleAt : m 111 = ((payloadEnd w xs-6 : ℕ) : ℤ)
  handleDim : m 112 = a.n
  log : m 113 = p.logBase a
  vecLen : m 114 = (2*a.n : ℕ)
  basisAt : m 115 = (w.ptr+3 : ℕ)
  vectorAt : m 116 = ((payloadEnd w xs-6-2*a.n : ℕ) : ℤ)
  handleLen : m 141 = 6
  headLen : m 142 = 4

theorem ParentRegisters.keep {p : Prices} {a : Input} {w : Window} {xs : List ℤ} {m u : Memory}
    (r : ParentRegisters p a w xs m)
    (f : ∀ i, (4 ≤ i ∧ i ≤ 7) ∨ (110 ≤ i ∧ i ≤ 116) ∨ i = 141 ∨ i = 142 → u i = m i) :
    ParentRegisters p a w xs u :=
  ⟨(f 4 (by decide)).trans r.one,(f 5 (by decide)).trans r.zero,
    (f 6 (by decide)).trans r.two,(f 7 (by decide)).trans r.dim,
    (f 110 (by decide)).trans r.endAt,(f 111 (by decide)).trans r.handleAt,
    (f 112 (by decide)).trans r.handleDim,(f 113 (by decide)).trans r.log,
    (f 114 (by decide)).trans r.vecLen,(f 115 (by decide)).trans r.basisAt,
    (f 116 (by decide)).trans r.vectorAt,(f 141 (by decide)).trans r.handleLen,
    (f 142 (by decide)).trans r.headLen⟩

theorem parentLayout_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    (before : List ℤ) (x : Vec a.n) (hi : w.hi ≤ (rootWindow a).hi)
    (pk : PacketData w (before++wordsV x++p.handle a) m) :
    Path (p.window a) parentRegisters (block parentLayout) m 18
      (fun u => PacketData w (before++wordsV x++p.handle a) u ∧
        ParentRegisters p a w (before++wordsV x++p.handle a) u) := by
  let xs := (before++wordsV x)++p.handle a
  let b := w.ptr+1+before.length+2*a.n
  have len : xs.length = before.length+2*a.n+6 := by
    simp only [xs,List.length_append,vectorLength,Amplify.handle_length]
  have room : w.ptr+xs.length+1 ≤ w.hi := pk.room
  have above := w.above; have high := globalHi p a hi
  have atEnd : payloadEnd w xs = b+6 := by unfold payloadEnd b; omega
  have cursor : w.ptr+1+before.length = payloadEnd w xs-6-2*a.n := by unfold b at atEnd; omega
  have ptr := pk.base; have head : m w.ptr = xs.length := pk.head
  have h := stored_right (xs := before++wordsV x) pk.word
  rw [show w.ptr+1+(before++wordsV x).length = b by simp [b,vectorLength,Nat.add_assoc]] at h
  have nd : m b = a.n := by have h0 := h 0 (by rw [Amplify.handle_length]; decide); change m (b+0) = (a.n : ℤ) at h0; simpa using h0
  have log : m (b+3) = p.logBase a := h 3 (by rw [Amplify.handle_length]; decide)
  have br : b+6 ≤ (p.window a).hi := by unfold payloadEnd at atEnd; omega
  let prefixOps : Ops :=
    [.const 4 1, .const 5 0, .const 6 2, .const 141 6, .const 142 4,
      .load 110 0, .add 110 0 110, .add 110 110 4]
  let suffixOps : Ops :=
    [.sub 111 110 141, .load 112 111, .add 113 111 6, .add 113 113 4, .load 113 113,
      .add 114 112 112, .add 115 0 6, .add 115 115 4, .sub 116 111 114, .add 7 112 5]
  have hne (r : ℕ) (hr : r ≤ 257) : w.ptr ≠ r := by omega
  have lenEq : (w.ptr : ℤ)+xs.length+1 = (↑(b+6) : ℤ) := by push_cast; omega
  have lenWord : addressBits xs.length ≤ ((p.window a).env 0).width :=
    addressWord (p.window a) (show xs.length ≤ (p.window a).hi by omega)
  have preSafe : safeBlock (p.window a) prefixOps m := by
    collect_eval [prefixOps,ptr,head,lenWord,hne,Nat.reduceLeDiff]
  have preWrites : writesIn parentRegisters prefixOps m := by collect_eval [prefixOps,parentRegisters]
  generalize ht : evalBlock prefixOps m = t
  have preFrame : SameOutside parentRegisters m t := ht ▸ evalBlock_frame preWrites
  have r110 : t 110 = (↑(b+6) : ℤ) := by rw [← ht]; collect_eval [prefixOps,ptr,head,lenEq,hne,Nat.reduceLeDiff]
  have r0 : t 0 = w.ptr := (preFrame 0 (by decide)).trans ptr
  have r4 : t 4 = 1 := by rw [← ht]; collect_eval [prefixOps]
  have r5 : t 5 = 0 := by rw [← ht]; collect_eval [prefixOps]
  have r6 : t 6 = 2 := by rw [← ht]; collect_eval [prefixOps]
  have r141 : t 141 = 6 := by rw [← ht]; collect_eval [prefixOps]
  have r142 : t 142 = 4 := by rw [← ht]; collect_eval [prefixOps]
  have td : t b = a.n := (preFrame _ (by simp [parentRegisters]; omega)).trans nd
  have tl : t (b+3) = p.logBase a := (preFrame _ (by simp [parentRegisters]; omega)).trans log
  have nL1 : b+3 ≠ 111 := by omega
  have nL2 : b+3 ≠ 112 := by omega
  have nL3 : b+3 ≠ 113 := by omega
  have handle : (↑(b+6) : ℤ)-6 = b := by omega
  have castLog : ((b : ℤ)+2+1).toNat = b+3 := by omega
  have castLog' : ((b : ℤ)+3).toNat = b+3 := by omega
  have wn : addressBits a.n ≤ ((p.window a).env 0).width :=
    addressWord (p.window a) (show a.n ≤ (p.window a).hi by dsimp [b] at br; omega)
  have wLog : addressBits (p.logBase a) ≤ ((p.window a).env 0).width :=
    p.handle_bits_zero a (z := (p.logBase a : ℤ)) (by simp [Prices.handle])
  have ub : (b : ℤ)+2+1 = (↑(b+3) : ℤ) := by omega
  have safe : safeBlock (p.window a) suffixOps t := by
    simp (config := {maxSteps := 12000}) [suffixOps,safeBlock,safeOp,Named.Op.lower,regAddr,
      Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,Int.toNat_natCast,
      r0,r4,r5,r6,r110,r141,td,tl,handle,castLog,castLog',(by omega),nL1,nL2,nL3,wn,wLog,ub]
    repeat' first | apply And.intro | exact True.intro
    all_goals first | omega | (apply addressWord; omega) | (apply intAddressWord <;> omega)
  have write : writesIn parentRegisters suffixOps t := by collect_eval [suffixOps,parentRegisters]
  let u := evalBlock suffixOps t
  have f := preFrame.trans (evalBlock_frame write)
  refine ⟨u,18,steps_append_eq rfl preSafe safe ht,le_rfl,f,
    packet_stable pk f (by intro i h; simp [parentRegisters]; omega),?_⟩
  change ParentRegisters p a w xs u
  constructor <;> collect_eval
    [u,suffixOps,r0,r4,r5,r6,r110,r141,r142,td,tl,handle,castLog,castLog',atEnd,cursor]
  all_goals push_cast <;> omega

end LinftySVP.Layered.Enumeration.Impl.Collect
