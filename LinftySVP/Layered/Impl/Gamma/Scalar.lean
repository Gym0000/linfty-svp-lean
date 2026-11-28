import LinftySVP.Layered.Impl.Gamma.Charge
import LinftySVP.Layered.Impl.Gamma.Range

/-! Direct-register scalar loops. Their arithmetic price is independent of the
absolute address of the Gamma packet and the relocation of the caller. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Scalar
open Algorithm Structured Kit

def checked (cells b : ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: rest, m => (∀ d, op.lower bank 0 ≠ .fairBit d) ∧
      (∀ a ∈ memoryAddresses m (op.lower bank 0).instruction, a < cells) ∧
      (∀ z ∈ operands m (op.lower bank 0).instruction, bits z ≤ b) ∧
      checked cells b rest ((op.lower bank 0).eval m false)

theorem checked.block {w b ops m} (h : checked w.hi b ops m) (width : b ≤ (w.env 0).width) :
    Charge.Steps w b (Layered.block ops) m (evalBlock ops m) ops.length := by
  induction ops generalizing m with
  | nil => exact Charge.Steps.skip w b m
  | cons op rest ih =>
    have safe : safeOp w m (op.lower bank 0) :=
      ⟨h.2.1, fun z hz => (h.2.2.1 z hz).trans width⟩
    have small : Charge.arithmeticFits b m (op.lower bank 0).instruction := by
      have word := h.2.2.1
      cases he : (op.lower bank 0).instruction <;>
        simp_all [Charge.arithmeticFits,operands]
    simpa only [Layered.block,evalBlock,List.length_cons,Nat.add_comm 1] using
      (Charge.Steps.atom op h.1 safe small).seq (ih h.2.2.2)

/-- Halving uses only the current nonnegative word and the fixed divisor 2. -/
theorem bitCount {w : Window} {m : Memory} {b : ℕ} (x c : ℕ)
    (value : m 70 = x) (count : m 72 = c) (one : m 9 = 1) (two : m 73 = 2)
    (room : 256 < w.hi) (twoBits : 2 ≤ b) (width : b ≤ (w.env 0).width)
    (valueBits : addressBits x ≤ b) (countBits : addressBits (c+x.size) ≤ b) :
    ∃ u, Charge.Steps w b Range.bitCount m u (5*x.size+3) ∧
      SameOutside Range.bitWrites m u ∧ u 70 = 0 ∧ u 72 = ((c+x.size : ℕ) : ℤ) := by
  induction x using Nat.strong_induction_on generalizing m c with
  | h x ih =>
    have control : ctl ∈ Range.bitWrites := by simp [Range.bitWrites]
    by_cases h : x = 0
    · subst x
      exact ⟨_,Charge.Steps.whileDone (by simp [value]) room (value ▸ valueBits.trans width),
        (SameOutside.refl _ _).update control 1, by simp [Finsupp.update_apply, show ctl = 256 from rfl, value],
        by simp [Finsupp.update_apply, show ctl = 256 from rfl, count]⟩
    · have hx : 0 < x := Nat.pos_of_ne_zero h
      have pos : 0 < m 70 := by rw [value]; exact_mod_cast hx
      let u := (evalBlock Range.bitOps m).update ctl 1
      have guard : bits (m 70) ≤ (w.env 0).width := value ▸ valueBits.trans width
      have cw : addressBits c ≤ b := (Nat.size_le_size (Nat.le_add_right c x.size)).trans countBits
      have tw : bits (2 : ℤ) ≤ b := twoBits
      have ow : bits (1 : ℤ) ≤ b := by change 1 ≤ b; omega
      have safe : checked w.hi b Range.bitOps m := by
        simp [Range.bitOps,checked,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
          operands,memoryAddresses,value,count,one,two,valueBits,cw,
          ow,tw]
        omega
      have touched : writesIn Range.bitWrites Range.bitOps m := by
        simp [Range.bitOps,Range.bitWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
      have same := (evalBlock_frame touched).update control 1
      have q : u 70 = ((x/2 : ℕ) : ℤ) := by
        simp [u,Range.bitOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          value,two,show ctl = 256 from rfl]
      have j : u 72 = ((c+1 : ℕ) : ℤ) := by
        simp [u,Range.bitOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          one,count,show ctl = 256 from rfl]
      have eq : c+1+(x/2).size = c+x.size := by rw [Range.size_halve hx]; omega
      obtain ⟨v, rest, after, zero, answer⟩ := ih (x/2) (Nat.div_lt_self hx (by decide))
        (c+1) q j ((same 9 (by decide)).trans one) ((same 73 (by decide)).trans two)
        ((Nat.size_le_size (Nat.div_le_self ..)).trans valueBits) (eq ▸ countBits)
      refine ⟨v, ?_, same.trans after, zero, eq ▸ answer⟩
      rw [Range.bitCount, show 5*x.size+3 = 1+2+2+(5*(x/2).size+3) by
        rw [Range.size_halve hx,Nat.mul_add]; omega]
      exact Charge.Steps.whileMore (r := (70 : Fin 256)) pos room guard (safe.block width) rest

def powerBody (base exp dst : Fin 256) : Ops := [.mul dst dst base, .sub exp exp 9]

def power (base exp dst : Fin 256) : Text :=
  .seq (block [.const dst 1]) (.whilePos exp (block (powerBody base exp dst)))

def powerWrites (exp dst : Fin 256) : Finset ℕ := {exp.val,dst.val,ctl}

private theorem power_loop {w : Window} {b B E : ℕ} {base exp dst : Fin 256}
    (ba : base.val ≠ exp.val) (bd : base.val ≠ dst.val)
    (ed : exp.val ≠ dst.val) (eo : exp.val ≠ 9) (do' : dst.val ≠ 9)
    (posB : 1 ≤ B) (room : 256 < w.hi) (oneWidth : 1 ≤ b) (width : b ≤ (w.env 0).width)
    (wordB : B.size ≤ b) (wordE : E.size ≤ b) (wordPow : (B^E).size ≤ b) :
    ∀ left i, i+left = E → ∀ m : Memory, m base.val = B → m 9 = 1 →
      m exp.val = (left : ℤ) → m dst.val = ((B^i : ℕ) : ℤ) →
      ∃ u, Charge.Steps w b (.whilePos exp (block (powerBody base exp dst))) m u (5*left+3) ∧
        SameOutside (powerWrites exp dst) m u ∧ u dst.val = ((B^E : ℕ) : ℤ) := by
  have owned : ctl ∈ powerWrites exp dst := by simp [powerWrites]
  have cne (r : Fin 256) : r.val ≠ 256 := Nat.ne_of_lt r.isLt
  intro left
  induction left with
  | zero =>
    intro i eq m mp mo rem value
    have h : i = E := by omega
    subst i
    have word : bits (m exp.val) ≤ (w.env 0).width := by rw [rem]; exact Nat.zero_le _
    exact ⟨_,Charge.Steps.whileDone (by simp [rem]) room word,(SameOutside.refl _ _).update owned 1,
      by simpa [Finsupp.update_apply,show ctl = 256 from rfl,cne] using value⟩
  | succ left ih =>
    intro i eq m mp mo rem value
    have baseHi := base.isLt.trans room
    have expHi := exp.isLt.trans room
    have dstHi := dst.isLt.trans room
    have pos : 0 < m exp.val := by rw [rem]; exact_mod_cast Nat.succ_pos left
    have wb : addressBits (left+1) ≤ b := (Nat.size_le_size (show left+1 ≤ E by omega)).trans wordE
    have wb' : bits ((left : ℤ)+1) ≤ b := by exact_mod_cast wb
    have va : addressBits (B^i) ≤ b :=
      (Nat.size_le_size (Nat.pow_le_pow_right posB (show i ≤ E by omega))).trans wordPow
    have va' : bits ((B : ℤ)^i) ≤ b := by rw [← Int.natCast_pow]; exact va
    have oneWord : bits (1 : ℤ) ≤ b := oneWidth
    have safe : checked w.hi b (powerBody base exp dst) m := by
      simp [powerBody,checked,Named.Op.lower,bank,Op.instruction,Op.eval,
        Finsupp.update_apply,operands,memoryAddresses,mp,mo,rem,value,baseHi,expHi,dstHi,
        ed,Ne.symm do',oneWord,wb',va',show addressBits B ≤ b from wordB]
      omega
    have touched : writesIn (powerWrites exp dst) (powerBody base exp dst) m := by
      simp [powerBody,powerWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
    let v := (evalBlock (powerBody base exp dst) m).update ctl 1
    have same := (evalBlock_frame touched).update owned 1
    have stepValue : v dst.val = ((B^(i+1) : ℕ) : ℤ) := by
      simp [v,powerBody,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,value,mp,
        show ctl = 256 from rfl,cne,Ne.symm ed,pow_succ]
    have stepCount : v exp.val = (left : ℤ) := by
      simp [v,powerBody,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        rem,mo,show ctl = 256 from rfl,cne,ed,Ne.symm do']
    obtain ⟨u, rest, frame, out⟩ := ih (i+1) (by omega) v
      ((same _ (by simp [powerWrites,ba,bd,show ctl = 256 from rfl,cne])).trans mp)
      ((same 9 (by simp [powerWrites,Ne.symm eo,Ne.symm do',show ctl = 256 from rfl])).trans mo)
      stepCount stepValue
    refine ⟨u, ?_, same.trans frame, out⟩
    rw [show 5*(left+1)+3 = 1+2+2+(5*left+3) by omega]
    exact Charge.Steps.whileMore pos room (rem ▸ wb.trans width) (safe.block width) rest

theorem power_run {w : Window} {m : Memory} {b B E : ℕ} {base exp dst : Fin 256}
    (ba : base.val ≠ exp.val) (bd : base.val ≠ dst.val)
    (ed : exp.val ≠ dst.val) (eo : exp.val ≠ 9) (do' : dst.val ≠ 9)
    (posB : 1 ≤ B) (room : 256 < w.hi) (oneWidth : 1 ≤ b) (width : b ≤ (w.env 0).width)
    (wordB : B.size ≤ b) (wordE : E.size ≤ b) (wordPow : (B^E).size ≤ b)
    (value : m base.val = B) (count : m exp.val = E) (one : m 9 = 1) :
    ∃ u, Charge.Steps w b (power base exp dst) m u (5*E+4) ∧
      SameOutside (powerWrites exp dst) m u ∧ u dst.val = ((B^E : ℕ) : ℤ) := by
  have hi := dst.isLt.trans room
  have ow : bits (1 : ℤ) ≤ b := oneWidth
  let ops : Ops := [.const dst 1]
  have safe : checked w.hi b ops m := by
    simp [ops,checked,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,hi,ow]
  let v := evalBlock ops m
  have fm : SameOutside (powerWrites exp dst) m v :=
    evalBlock_frame (by simp [ops,powerWrites,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have mv : v base.val = B := by
    simpa [v,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bd] using value
  have cv : v exp.val = E := by
    simpa [v,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ed] using count
  have ov : v 9 = 1 := (fm _ (by simp [powerWrites,Ne.symm eo,Ne.symm do',show ctl = 256 from rfl])).trans one
  have dv : v dst.val = ((B^0 : ℕ) : ℤ) := by simp [v,ops,evalBlock,Named.Op.lower,bank,Op.eval]
  obtain ⟨u,path,fr,out⟩ := power_loop ba bd ed eo do' posB room oneWidth width
    wordB wordE wordPow E 0 (by simp) v mv ov cv dv
  refine ⟨u, ?_,fm.trans fr,out⟩
  rw [show 5*E+4 = ops.length + (5*E+3) by simp [ops]; omega]
  exact (safe.block width).seq path

end LinftySVP.Layered.Main.Impl.Gamma.Scalar
