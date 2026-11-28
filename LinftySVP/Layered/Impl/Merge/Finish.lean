import LinftySVP.Layered.Impl.Merge.CopyReply
import LinftySVP.Layered.Impl.Merge.WireFacts

/-! Publish a successful retained array, or just the actual negative reason.
This suffix also repositions break-cell 257 and preserves the caller frame. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Finish
open Algorithm Structured Kit Model
open Machine (Reg)

abbrev head : Ops := [.sub 24 12 66,.add 20 0 13]
abbrev failure : Ops := [.store 0 13,.store 20 66,.add 20 20 13,.store 1 20]
abbrev success : Ops := [.mul 21 63 41,.add 22 21 14,.store 0 22,.store 20 12,
  .add 20 20 13,.store 20 63,.add 20 20 13,Machine.mov 22 62]

structure Start (w : Window) (m : Memory) (status : ℤ) : Prop where
  base : m 0 = w.ptr
  br : m 1 = 257
  top : m 2 = w.hi
  live : m 5 = 0
  zero : m 12 = 0
  one : m 13 = 1
  statusReg : m 66 = status

private theorem prep {w : Window} {m : Memory} {status : ℤ} (s : Start w m status)
    (fit : w.ptr+1 ≤ w.hi) (word : bits status ≤ (w.env 0).width) :
    let u := evalBlock head m
    Steps w (block head) m u 2 ∧ SameOutside ({20,24}:Finset ℕ) m u ∧ u 20 = (w.ptr+1 : ℕ) ∧ u 24 = -status := by
  have hi := w.above
  have pw : addressBits w.ptr ≤ _ := Rank.address_word w (show w.ptr ≤ w.hi by omega)
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  obtain ⟨base,br,top,live,zero,one,st⟩ := s
  have safe : safeBlock w head m := by
    simp [head,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,base,zero,one,st,pw,oneW,word,show bits (0:ℤ)=0 from rfl]; omega
  exact ⟨Steps.block _ safe,evalBlock_frame (by simp [head,writesIn,Named.Op.lower,bank,Op.writeAddress]),
    by simp [head,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,one,zero,st]⟩

private theorem ctrl_packet {w : Window} {m : Memory} {xs : List ℤ} (p : PacketData w xs m) :
    PacketData w xs (m.update ctl 1) := by
  have high := w.above
  obtain ⟨a,b,c,d,e,f,g⟩ := p
  constructor <;> simp [Finsupp.update_apply,show ctl = 256 from rfl,show w.ptr ≠ 256 by omega,a,b,c,d,e,f]
  intro i hi
  simp [show w.ptr+1+i ≠ 256 by omega,g i hi]

theorem error_steps {w : Window} {m : Memory} (e : Stop) (s : Start w m (-((e.ctorIdx+1 : ℕ):ℤ)))
    (fit : w.ptr+2 ≤ w.hi) :
    ∃ z k, Steps w Machine.finish m z k ∧ k ≤ 10 ∧ SameOutside (footprint w) m z ∧
      PacketData w (answerWords (α := List (Vec 0)) listWords (.error e)) z := by
  let reason : ℤ := -((e.ctorIdx+1 : ℕ):ℤ)
  have hi := w.above
  have tiny : bits reason ≤ 3 := by cases e <;> decide
  have three : 3 ≤ (w.env 0).width := (by decide : bits (7:ℤ) = 3) ▸ Rank.address_word w (show 7 ≤ w.hi by omega)
  have sw := tiny.trans three
  obtain ⟨begin,f,p,test⟩ := prep s (by omega) sw
  let u := evalBlock head m
  have rr : u 66 = reason := (f 66 (by decide)).trans s.statusReg
  have one := (f 13 (by decide)).trans s.one
  have br := (f 1 (by decide)).trans s.br
  have base := (f 0 (by decide)).trans s.base
  let tr : List Mixed.Line := [.small (.store 0 13 w.ptr 1),.word (.store 20 66 (w.ptr+1) reason),
    .small (.add 20 20 13 (w.ptr+1) 1),.small (.store 1 20 257 (w.ptr+2))]
  let d : Finset ℕ := {w.ptr,w.ptr+1,20,257}
  have valid : Mixed.valid w d tr u := by
    simp (disch := omega) [tr,d,Mixed.valid,Mixed.Line.legal,Mixed.Line.put,Words.Instruction.legal,
      Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,
      Signed.Line.value,Finsupp.update_apply,base,br,one,rr,p,sw] <;>
      (repeat' apply And.intro) <;> first | assumption | omega | ((repeat' split) <;> first | assumption | omega)
  obtain ⟨safe,wrote,mem⟩ := Mixed.trace (by omega) valid
  change evalBlock failure u = _ at mem
  let v := evalBlock failure u
  have fr : SameOutside d u v := evalBlock_frame wrote
  have out : v w.ptr = 1 ∧ v (w.ptr+1) = reason ∧ v 257 = (w.ptr+2 : ℕ) := by
    rw [show v = _ from mem]
    simp (disch := omega) [tr,Mixed.replay,Mixed.Line.put,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Signed.Line.dest,Signed.Line.put,Signed.Line.value,Finsupp.update_apply] <;>
      (repeat' apply And.intro) <;> (repeat' split) <;> first | assumption | omega | rfl
  have fst : PacketData w [reason] v := by
    refine ⟨(fr 0 (by simp [d]; omega)).trans base,(fr 1 (by simp [d]; omega)).trans br,
      (fr 2 (by simp [d]; omega)).trans ((f 2 (by decide)).trans s.top),by change v 257 = (w.ptr+1+1 : ℕ); convert out.2.2 using 2 <;> omega,by change w.ptr+1+1 ≤ _; omega,out.1,?_⟩
    intro i hi; have : i=0 := by simp at hi; omega
    subst i; simpa using out.2.1
  have bankOK : ctl < w.hi := by change 256 < _; omega
  have width : bits (-reason) ≤ (w.env 0).width := by simpa [bits,FasterSVP.RAM.bits] using sw
  have pos : 0 < u 24 := by rw [test]; change 0 < -reason; dsimp [reason]; omega
  have branch := Steps.ifTrue (r := (24:Reg)) (m := u) pos bankOK (test ▸ width) (Steps.block failure safe)
    (b := Machine.chain [block success,Machine.countdown 21 (block CopyReply.ops),.atom (.store 1 20)])
  have full := Steps.ifFalse (r := (5:Reg)) (a := .skip) (m := m) (by change ¬ 0 < m 5; rw [s.live]; omega) bankOK
    (by change bits (m 5) ≤ _; rw [s.live]; exact Nat.zero_le _) (begin.seq (branch.seq (Steps.skip w v)))
  have smallFrame : ({20,24}:Finset ℕ) ⊆ footprint w := (by decide : ({20,24}:Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left
  have df : d ⊆ footprint w := by
    intro a ha; simp only [d,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [footprint] <;> omega
  exact ⟨_,10,full,le_rfl,((f.mono smallFrame).trans (fr.mono df)).update (by simp [footprint,show ctl=256 from rfl]) 1,
    ctrl_packet fst⟩

private theorem success_head {w : Window} {m : Memory} (out len stride : ℕ)
    (base : m 0 = w.ptr) (ptr : m 20 = (w.ptr+1 : ℕ)) (source : m 62 = out)
    (length : m 63 = len) (words : m 41 = stride) (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2)
    (space : w.ptr+3 ≤ out) (cap : out+len*stride ≤ w.hi) (lf : len ≤ w.hi) (sf : stride ≤ w.hi) :
    let v := evalBlock success m
    let d : Finset ℕ := {20,21,22,w.ptr,w.ptr+1,w.ptr+2}
    Steps w (block success) m v 8 ∧ SameOutside d m v ∧
      v w.ptr = (len*stride+2 : ℕ) ∧ v (w.ptr+1) = 0 ∧ v (w.ptr+2) = len ∧
      v 20 = (w.ptr+3 : ℕ) ∧ v 21 = (len*stride : ℕ) ∧ v 22 = out := by
  let k := len*stride
  let tr : List Words.Instruction := [.mul 21 63 41 len stride,.add 22 21 14 k 2,.store 0 22 w.ptr (k+2),
    .store 20 12 (w.ptr+1) 0,.add 20 20 13 (w.ptr+1) 1,.store 20 63 (w.ptr+2) len,
    .add 20 20 13 (w.ptr+2) 1,.add 22 62 12 out 0]
  let d : Finset ℕ := {20,21,22,w.ptr,w.ptr+1,w.ptr+2}
  have above := w.above
  have ok : Words.valid w d tr m := by
    simp [tr,d,k,Words.valid,Words.Instruction.legal,Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,
      Finsupp.update_apply,base,ptr,source,length,words,one,two,zero] <;>
      (repeat' apply And.intro) <;> first | assumption | omega | ((repeat' split) <;> first | assumption | omega)
  obtain ⟨safe,fr,e⟩ := Words.trace (by change 256 < _; omega) ok
  change evalBlock success m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp [tr,k,Words.replay,Words.Instruction.dest,Words.Instruction.value,Words.Instruction.put,Finsupp.update_apply] <;>
      (repeat' apply And.intro) <;> (repeat' split) <;> first | assumption | omega | rfl

theorem ok_steps {w : Window} {m : Memory} (xs : List ℤ) (out len stride : ℕ) (count : xs.length = len*stride)
    (s : Start w m 0) (source : m 62 = out) (length : m 63 = len) (wordSize : m 41 = stride) (two : m 14 = 2)
    (raw : Frame.Stored m out xs) (width : ∀ x ∈ xs, bits x ≤ (w.env 0).width)
    (space : w.ptr+3 ≤ out) (cap : out+len*stride ≤ w.hi) (lf : len ≤ w.hi) (sf : stride ≤ w.hi) :
    ∃ z k, Steps w Machine.finish m z k ∧ k ≤ 8*xs.length+20 ∧ SameOutside (footprint w) m z ∧
      PacketData w (0::(len:ℤ)::xs) z := by
  have high := w.above
  have bankOK : ctl < w.hi := by change 256 < _; omega
  obtain ⟨first,fr,wp,sign⟩ := prep s (by omega) (Nat.zero_le _)
  let u := evalBlock head m
  let v := evalBlock success u
  let d : Finset ℕ := {20,21,22,w.ptr,w.ptr+1,w.ptr+2}
  obtain ⟨init,fi,header,tag,n,dp,num,read⟩ := success_head out len stride ((fr 0 (by decide)).trans s.base) wp
    ((fr 62 (by decide)).trans source) ((fr 63 (by decide)).trans length) ((fr 41 (by decide)).trans wordSize)
    ((fr 12 (by decide)).trans s.zero) ((fr 13 (by decide)).trans s.one) ((fr 14 (by decide)).trans two) space cap lf sf
  have lo (j : ℕ) (bound : j < 20) := (fi j (by simp [d] at *; omega)).trans (fr j (by simp; omega))
  have word (j : ℕ) (bound : out ≤ j) := (fi j (by simp [d]; omega)).trans (fr j (by simp; omega))
  obtain ⟨y,copy,f,done,endp⟩ := CopyReply.steps xs v (w.ptr+3) out (fun i hi =>
    (word _ (by omega)).trans (raw i hi)) dp read (count.symm ▸ num) ((lo 13 (by decide)).trans s.one)
    (by omega) space (count.symm ▸ cap) width
  have ahead (i : ℕ) (b : 256 < i) (l : i < w.ptr+3) := f i (by
    simp only [CopyReply.writes,CopyReply.regs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      cellRange,Finset.mem_Ico,not_or,show ctl=256 from rfl]; omega)
  have reg (i : ℕ) (b : i < 13) := f i (by
    simp only [CopyReply.writes,CopyReply.regs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      cellRange,Finset.mem_Ico,not_or,show ctl=256 from rfl]; omega)
  have br := (reg 1 (by decide)).trans ((lo 1 (by decide)).trans s.br)
  have endBound : w.ptr+3+xs.length ≤ w.hi := by omega
  have aw : addressBits (w.ptr+3+xs.length) ≤ _ := Rank.address_word w endBound
  have aw' : bits ((w.ptr:ℤ)+3+xs.length) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_ofNat] using Rank.address_word w endBound
  have sp : bits (257:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 257 ≤ w.hi)
  have store := Steps.atom (w := w) (m := y) (.store 1 (20:Reg)) (by simp [Named.Op.lower]) (by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,br,endp,aw',sp] <;> omega)
  let z := y.update 257 (↑(w.ptr+3+xs.length) : ℤ)
  have write : Steps w (.atom (.store 1 20)) y z 1 := by simpa [z,Named.Op.lower,bank,Op.eval,br,endp] using store
  have data : PacketData w (0::(len:ℤ)::xs) z := by
    have same (i : ℕ) (h : 257 < i) : z i=y i := by simp [z,Finsupp.update_apply,ne_of_gt h]
    refine ⟨by simpa [z,Finsupp.update_apply] using (reg 0 (by decide)).trans ((lo 0 (by decide)).trans s.base),
      by simpa [z,Finsupp.update_apply] using br,
      by simpa [z,Finsupp.update_apply] using (reg 2 (by decide)).trans ((lo 2 (by decide)).trans s.top),
      by simp [z]; omega,by simp; omega,?_,?_⟩
    · rw [same _ high,ahead _ (by omega) (by omega),header]; simp [count,Nat.add_assoc]
    · intro i hi
      cases i with
      | zero => simpa using (same (w.ptr+1) (by omega)).trans ((ahead _ (by omega) (by omega)).trans tag)
      | succ i =>
        cases i with
        | zero => simpa [Nat.add_assoc] using (same (w.ptr+2) (by omega)).trans ((ahead _ (by omega) (by omega)).trans n)
        | succ i =>
          have v := (same (w.ptr+3+i) (by omega)).trans (done i (by simpa using hi))
          simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using v
  have arm := init.seq (copy.seq (write.seq (Steps.skip w z)))
  have no := Steps.ifFalse (r := (24:Reg)) (a := block failure) (m := u)
    (by change ¬ 0 < u 24; rw [sign]; omega) bankOK (by change bits (u 24) ≤ _; rw [sign]; exact Nat.zero_le _) arm
  have run := Steps.ifFalse (r := (5:Reg)) (a := .skip) (m := m) (by change ¬ 0 < m 5; rw [s.live]; omega)
    bankOK (by change bits (m 5) ≤ _; rw [s.live]; exact Nat.zero_le _) (first.seq (no.seq (Steps.skip w _)))
  have fi' : d ⊆ footprint w := by
    intro i hi; simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [footprint] <;> omega
  have fc : CopyReply.writes (w.ptr+3) xs.length ⊆ footprint w := by
    intro i hi
    simp only [CopyReply.writes,CopyReply.regs,footprint,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      cellRange,Finset.mem_Ico,Finset.mem_range,show ctl=256 from rfl] at hi ⊢
    omega
  have smallFrame : ({20,24}:Finset ℕ) ⊆ footprint w := (by decide : ({20,24}:Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left
  have fz : SameOutside (footprint w) m z :=
    (((fr.mono smallFrame).trans (fi.mono fi')).trans (f.mono fc)).update (by simp [footprint]) _
  have cc : ctl ∈ footprint w := by simp [footprint,show ctl=256 from rfl]
  exact ⟨_,_,run,by omega,(fz.update cc 1).update cc 1,ctrl_packet (ctrl_packet data)⟩

end LinftySVP.Layered.Main.Impl.Merge.Finish
