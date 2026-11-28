import LinftySVP.Layered.Impl.Merge.Signed

/-! The signed binary length accumulator in the original matrix scan and in
the two sampler counters. Its running time counts the divisions by two. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.BitLength
open Algorithm Structured Kit
open Machine (Reg)

def writes (dst : Reg) : Finset ℕ := {215,216,dst.val,ctl}

private theorem loop {w : Window} (dst : Reg) (apart : dst.val < 200) (low : 15 < dst.val)
    (m : Memory) (v a : ℕ) (input : m 215 = v) (out : m dst.val = a)
    (one : m 13 = 1) (two : m 14 = 2) (room : 256 < w.hi) (word : v.size ≤ (w.env 0).width)
    (bound : bits ((a+v.size : ℕ) : ℤ) ≤ (w.env 0).width) :
    let ops : Ops := [.add dst dst 13,.ediv 215 215 14]
    ∃ z, Steps w (.whilePos 215 (block ops)) m z (5*v.size+3) ∧ SameOutside (writes dst) m z ∧
      z dst.val = (a+v.size : ℕ) := by
  let ops : Ops := [.add dst dst 13,.ediv 215 215 14]
  have twoW : bits (2:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  induction v using Nat.strong_induction_on generalizing m a with
  | h v ih =>
    have check : bits (m 215) ≤ (w.env 0).width := input ▸ word
    by_cases zero : v = 0
    · subst v
      have run := Steps.whileDone (r := (215 : Reg)) (m := m) (body := block ops)
        (by change ¬0 < m 215; omega) room check
      refine ⟨_,by simpa using run,(SameOutside.refl _ _).update (by simp [writes]) 1,?_⟩
      simpa [Finsupp.update_apply,show ctl = 256 from rfl,show dst.val ≠ 256 by omega] using out
    have half : (v/2).size+1 = v.size := by
      have e := congrArg List.length (Preprocessing.NatEncoding.bits_cons v (Nat.pos_of_ne_zero zero))
      simpa only [List.length_cons,Nat.size_eq_bits_len] using e.symm
    have aw : addressBits a ≤ (w.env 0).width := (cast_bits_le (show a ≤ a+v.size by omega)).trans bound
    have vw : addressBits v ≤ (w.env 0).width := word
    let u := evalBlock ops m
    let t := u.update ctl 1
    have safe : safeBlock w ops m := by
      simp (disch := omega) [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
        operands,memoryAddresses,Finsupp.update_apply,ite_eq_right,out,input,one,two,oneW,twoW,aw,vw]; omega
    have frame : SameOutside (writes dst) m t :=
      (evalBlock_frame (ops := ops) (by simp [ops,writesIn,writes,Named.Op.lower,bank,Op.writeAddress])).update (by simp [writes]) 1
    have vals : t 215 = (↑(v/2) : ℤ) ∧ t dst.val = (a+1 : ℕ) := by
      simp (disch := omega) [t,u,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        ite_eq_right,show ctl = 256 from rfl,out,input,one,two]
    have total : (a+1)+(v/2).size = a+v.size := by omega
    obtain ⟨z,rest,fr,answer⟩ := ih (v/2) (by omega) t (a+1) vals.1 vals.2
      ((frame 13 (by simp [writes,show ctl = 256 from rfl]; omega)).trans one)
      ((frame 14 (by simp [writes,show ctl = 256 from rfl]; omega)).trans two) (by omega) (total ▸ bound)
    have whole := Steps.whileMore (r := (215 : Reg)) (m := m) (by change 0 < m 215; omega)
      room check (Steps.block _ safe) rest
    refine ⟨_,?_,frame.trans fr,total ▸ answer⟩
    convert whole using 1
    change 5*v.size+3 = 1+2+2+(5*(v/2).size+3); omega

theorem steps {w : Window} (dst src : Reg) (m : Memory) (a : ℕ) (z : ℤ)
    (apart : dst.val < 200) (low : 15 < dst.val) (clean : src.val ≠ 215)
    (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2)
    (value : m src.val = z) (acc : m dst.val = a) (room : 256 < w.hi)
    (word : bits z ≤ (w.env 0).width) (total : bits ((a+bits z : ℕ) : ℤ) ≤ (w.env 0).width) :
    ∃ t k, Steps w (Machine.addBits dst src) m t k ∧ k ≤ 5*bits z+8 ∧
      SameOutside (writes dst) m t ∧ t dst.val = (a+bits z : ℕ) := by
  let start : Ops := [Machine.mov 215 src,.sub 216 12 src]
  let u := evalBlock start m
  have safe : safeBlock w start m := by
    simp (disch := omega) [start,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      operands,memoryAddresses,Finsupp.update_apply,ite_eq_right,zero,value,word,show bits (0:ℤ)=0 from rfl]
    omega
  have initial : SameOutside ({215,216} : Finset ℕ) m u :=
    evalBlock_frame (ops := start) (by simp [start,Machine.mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have uv : u 215 = z ∧ u 216 = -z := by
    simp [u,start,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,value,zero,clean]
  have wn : bits (-z) ≤ (w.env 0).width := by simpa [bits,FasterSVP.RAM.bits] using word
  have wtest : bits (u 216) ≤ _ := uv.2 ▸ wn
  have normalized : ∃ v i, Steps w (.ifPos 216 (.atom (Machine.mov 215 216)) .skip) u v i ∧
      i ≤ 3 ∧ SameOutside ({215,ctl} : Finset ℕ) u v ∧ v 215 = (z.natAbs : ℤ) := by
    by_cases neg : z < 0
    · have uz := (initial 12 (by decide)).trans zero
      have copy := Steps.atom (w := w) (m := u) (Machine.mov 215 216) (by simp [Machine.mov,Named.Op.lower]) (by
        simp [Machine.mov,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,uz,uv.2,wn,show bits (0:ℤ)=0 from rfl]
        omega)
      exact ⟨_,2,Steps.ifTrue (r := (216 : Reg)) (by change 0 < u 216; rw [uv.2]; omega) room wtest copy,
        by decide,(SameOutside.refl _ u).update (a := 215) (by decide) _,by
          simp [Machine.mov,Named.Op.lower,bank,Op.eval,uv.2,uz,Int.ofNat_natAbs_of_nonpos neg.le]⟩
    · exact ⟨_,3,Steps.ifFalse (r := (216 : Reg)) (m := u) (by change ¬0 < u 216; rw [uv.2]; omega)
        room wtest (Steps.skip w u),le_rfl,(SameOutside.refl _ u).update (a := ctl) (by decide) 1,
        by simpa [Finsupp.update_apply,show ctl = 256 from rfl,Int.natAbs_of_nonneg (le_of_not_gt neg)] using uv.1⟩
  obtain ⟨v,i,branch,ic,fr,mag⟩ := normalized
  have both := (initial.mono (show {215,216} ⊆ ({215,216,ctl}:Finset ℕ) by decide)).trans
    (fr.mono (show {215,ctl} ⊆ ({215,216,ctl}:Finset ℕ) by decide))
  obtain ⟨t,run,keep,result⟩ := loop dst apart low v z.natAbs a mag
    ((both dst.val (by simp [show ctl = 256 from rfl]; omega)).trans acc)
    ((both 13 (by decide)).trans one) ((both 14 (by decide)).trans two) room word total
  have path := (Steps.block _ safe).seq (branch.seq (run.seq (Steps.skip w t)))
  refine ⟨_,_,path,?_,(both.mono (by intro j hj; simp [writes] at *; tauto)).trans keep,result⟩
  change 2+(i+(5*z.natAbs.size+3+0)) ≤ 5*z.natAbs.size+8; omega

end LinftySVP.Layered.Main.Impl.Merge.BitLength
