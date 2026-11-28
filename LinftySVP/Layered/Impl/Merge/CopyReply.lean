import LinftySVP.Layered.Impl.Merge.Mixed
import LinftySVP.Layered.Impl.Merge.Frame

/-! Forward copying for the final public packet. The destination may overlap
the source. An emitted word is below all still unread source words. -/
namespace LinftySVP.Layered.Main.Impl.Merge.CopyReply
open Algorithm Structured Kit
open Machine (Reg)

abbrev ops : Ops := [.load 23 22,.store 20 23,.add 20 20 13,.add 22 22 13]
def regs : Finset ℕ := {20,21,22,23,ctl}
def writes (dest n : ℕ) := regs ∪ cellRange dest n

private theorem one {w : Window} {m : Memory} (dest src : ℕ) (v : ℤ) (left : m 20 = dest)
    (right : m 22 = src) (value : m src = v) (unit : m 13 = 1) (hi : 256 < dest) (order : dest ≤ src)
    (cap : src < w.hi) (word : bits v ≤ (w.env 0).width) :
    let z := evalBlock ops m
    Steps w (block ops) m z 4 ∧ SameOutside ({20,22,23,dest}:Finset ℕ) m z ∧
      z dest = v ∧ z 20 = (dest+1 : ℕ) ∧ z 22 = (src+1 : ℕ) := by
  let tr : List Mixed.Line := [.word (.load 23 22 src v),.word (.store 20 23 dest v),
    .small (.add 20 20 13 dest 1),.small (.add 22 22 13 src 1)]
  have valid : Mixed.valid w {20,22,23,dest} tr m := by
    simp (disch := omega) [tr,Mixed.valid,Mixed.Line.legal,Mixed.Line.put,Signed.Line.allowed,Signed.Line.put,
      Signed.Line.dest,Signed.Line.value,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,left,right,value,unit,word] <;>
      (repeat' apply And.intro) <;> first | assumption | omega | ((repeat' split) <;> omega)
  obtain ⟨safe,fr,e⟩ := Mixed.trace (by omega) valid
  change evalBlock ops m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (disch := omega) [tr,Mixed.replay,Mixed.Line.put,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply] <;> omega

theorem steps {w : Window} (xs : List ℤ) (m : Memory) (dest src : ℕ) (raw : Frame.Stored m src xs)
    (left : m 20 = dest) (right : m 22 = src) (remaining : m 21 = xs.length) (unit : m 13 = 1)
    (high : 256 < dest) (order : dest ≤ src) (cap : src+xs.length ≤ w.hi)
    (width : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w (Machine.countdown 21 (block ops)) m u (8*xs.length+3) ∧
      SameOutside (writes dest xs.length) m u ∧ Frame.Stored u dest xs ∧ u 20 = (dest+xs.length : ℕ) := by
  have bankOK : ctl < w.hi := by change 256 < _; omega
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  induction xs generalizing m src dest with
  | nil =>
    have done := Steps.whileDone (r := (21:Reg)) (m := m) (body := .seq (block ops) (.atom (.sub 21 21 13)))
      (by change ¬0 < m 21; simp [remaining]) bankOK (by change bits (m 21) ≤ _; simp [remaining,show bits (0:ℤ)=0 from rfl])
    refine ⟨_,done,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide)) 1,fun i h => by simp at h,?_⟩
    simpa [show ctl=256 from rfl,Finsupp.update_apply] using left
  | cons x xs ih =>
    have head := raw 0 (by simp)
    change m (src+0) = x at head
    rw [Nat.add_zero] at head
    obtain ⟨copy,fr,out,dp,sp⟩ := one dest src x left right head unit high order (by simp at cap; omega) (width x (by simp))
    let v := evalBlock ops m
    have cnt : v 21 = (xs.length+1 : ℕ) := (fr 21 (by simp; omega)).trans remaining
    have unit' : v 13 = 1 := (fr 13 (by simp; omega)).trans unit
    have wn : bits ((xs.length:ℤ)+1) ≤ (w.env 0).width := by
      simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show xs.length+1 ≤ w.hi by simp at cap; omega)
    have dec := Steps.atom (w := w) (m := v) (.sub (21:Reg) 21 13) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,cnt,unit',wn,wo]; omega)
    have decrease : Steps w (.atom (.sub 21 21 13)) v (v.update 21 xs.length) 1 :=
      by simpa [Named.Op.lower,bank,Op.eval,cnt,unit'] using dec
    let t := (v.update 21 (xs.length:ℤ)).update ctl 1
    have keep (j) (ne : j ≠ 21 ∧ j ≠ 256) : t j = v j := by simp [t,Finsupp.update_apply,show ctl=256 from rfl,ne.1,ne.2]
    have tail : Frame.Stored t (src+1) xs := by
      intro i hi
      have was := raw (i+1) (by simpa using hi)
      rw [keep _ (by omega),(fr _ (by simp; omega))]
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using was
    obtain ⟨z,rest,f,paid,endp⟩ := ih t (dest+1) (src+1) tail ((keep 20 (by decide)).trans dp)
      ((keep 22 (by decide)).trans sp) (by simp [t,Finsupp.update_apply,show ctl=256 from rfl]) ((keep 13 (by decide)).trans unit')
      (by omega) (by omega) (by simp at cap; omega) (fun z hz => width z (by simp [hz]))
    have run := Steps.whileMore (r := (21:Reg)) (m := m) (by change 0 < m 21; simp [remaining]) bankOK
      (by change bits (m 21) ≤ _; simpa [remaining] using wn) (copy.seq decrease) rest
    have small : ({20,22,23,dest}:Finset ℕ) ⊆ writes dest (x::xs).length := by
      intro j hj; simp only [writes,regs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,cellRange,Finset.mem_Ico,List.length_cons] at *; omega
    have back : SameOutside (writes dest (x::xs).length) m t :=
      ((fr.mono small).update (Finset.mem_union_left _ (by decide)) _).update (Finset.mem_union_left _ (by decide)) 1
    have nxt : writes (dest+1) xs.length ⊆ writes dest (x::xs).length := by
      intro i hi; rcases Finset.mem_union.mp hi with reg|cell
      · exact Finset.mem_union_left _ reg
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp cell
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by simp; omega⟩)
    refine ⟨_,by rw [List.length_cons,show 8*(xs.length+1)+3 = 1+(4+1)+2+(8*xs.length+3) by omega]; exact run,
      back.trans (f.mono nxt),?_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using endp⟩
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero,List.getElem_cons_zero]
      exact (f _ (by simp [writes,regs,cellRange,show ctl=256 from rfl]; omega)).trans ((keep dest (by omega)).trans out)
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using paid i (by simpa using hi)

end LinftySVP.Layered.Main.Impl.Merge.CopyReply
