import LinftySVP.Layered.Impl.Terminal.CoordinateSum
import LinftySVP.Layered.Impl.Terminal.CoordinateClass

namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Termination Merge
open private Machine.coordinate from LinftySVP.Layered.Impl.Terminal.Index

def pointerRegs : Finset ℕ := {110,111,112}
theorem advance_coords {w : Window} {m : Memory} {px pz pc : ℕ} (xp : m 110=px) (zp : m 111=pz) (cp : m 112=pc)
    (one : m 241=1) (two : m 242=2) (xr : px ≤ w.hi) (zr : pz ≤ w.hi) (cr : pc ≤ w.hi) (room : 256 < w.hi) :
    let u := evalBlock advanceCoords m
    Steps w (block advanceCoords) m u 3 ∧ SameOutside pointerRegs m u ∧ u 110=((px+2 : ℕ):ℤ) ∧
      u 111=((pz+2 : ℕ):ℤ) ∧ u 112=((pc+1 : ℕ):ℤ) := by
  let tr : List Words.Instruction := [.add 110 110 242 px 2,.add 111 111 242 pz 2,.add 112 112 241 pc 1]
  have checked : Words.valid w pointerRegs tr m := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,pointerRegs,xp,zp,cp,one,two]; omega
  obtain ⟨safe,f,eqn⟩ := Words.trace room checked
  change safeBlock w advanceCoords m at safe; change writesIn pointerRegs advanceCoords m at f; change evalBlock advanceCoords m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame f,?_,?_,?_⟩ <;> rw [eqn] <;>
    simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply]

def cellWrites := readRegs ∪ sumRegs ∪ classRegs ∪ pointerRegs
structure Cell (px pz pc : ℕ) (r : Fraction) (mask : ℕ) (m : Memory) : Prop where
  xp : m 110=px
  zp : m 111=pz
  cp : m 112=pc
  numerator : m 113=r.num
  denominator : m 114=(r.den : ℤ)
  code : m 127=(mask : ℤ)

structure Constants (ell : ℚ) (m : Memory) : Prop where
  ellNum : m 125=ell.num
  ellDen : m 126=(ell.den : ℤ)
  zero : m 240=0
  one : m 241=1
  two : m 242=2

private def staged : Text := .seq (block readOps) (.seq (block sumOps) (.seq (.seq (block compareOps) maskTest) (block advanceCoords)))
private theorem placed : Sequence.Equivalent staged Machine.coordinate := by intro pc; rfl

theorem coordinate_checked {w : Window} {m : Memory} {px pz pc : ℕ} (r : Fraction) (mask : ℕ) (ell x z : ℚ)
    (c : ℤ) (A B C M : ℕ) (cursor : Cell px pz pc r mask m) (consts : Constants ell m)
    (xl : 256 < px) (zl : 256 < pz) (cl : 256 < pc) (xr : px+1 < w.hi) (zr : pz+1 < w.hi) (cr : pc < w.hi)
    (xn : m px=x.num) (xd : m (px+1)=(x.den : ℤ)) (zn : m pz=z.num) (zd : m (pz+1)=(z.den : ℤ)) (cf : m pc=c)
    (rb : r.fits A) (xb : ratFits x B) (zb : ratFits z B) (eb : ratFits ell B) (cb : bits c ≤ C) (mb : bits (mask : ℤ) ≤ M)
    (budget : A+2*B+C+3 ≤ (w.env 0).width) (mw : M+2 ≤ (w.env 0).width) :
    ∃ u k, Steps w Machine.coordinate m u k ∧ k ≤ 33 ∧ SameOutside cellWrites m u ∧
      Cell (px+2) (pz+2) (pc+1) (addCoordinate r c x z) (2*mask+outsideDigit (2*x.num*ell.den) (ell.num*x.den)) u := by
  have room : 256 < w.hi := by omega
  have widen (a : ℚ) (h : ratFits a B) : ratFits a (w.env 0).width := ⟨h.1.trans (by omega),h.2.trans (by omega)⟩
  obtain ⟨read,f,data⟩ := read_coordinate px pz pc x z c cursor.xp cursor.zp cursor.cp consts.one xl zl cl xr zr cr
    xn xd zn zd cf (widen _ xb) (widen _ zb) (cb.trans (by omega))
  obtain ⟨sum_,g,num,den⟩ := coordinate_sum r x z c A B C data ((f 113 (by decide)).trans cursor.numerator)
    ((f 114 (by decide)).trans cursor.denominator) rb xb zb cb room (by omega)
  have fg := f.union_trans g
  obtain ⟨v,k,check,cost,h,code⟩ := compare_coordinate x ell mask B M ((g 115 (by decide)).trans data.xn)
    ((g 116 (by decide)).trans data.xd) ((fg 125 (by decide)).trans consts.ellNum) ((fg 126 (by decide)).trans consts.ellDen)
    ((fg 127 (by decide)).trans cursor.code) ((fg 240 (by decide)).trans consts.zero) ((fg 241 (by decide)).trans consts.one)
    ((fg 242 (by decide)).trans consts.two) xb eb mb room (by omega) mw
  have all := fg.union_trans h
  obtain ⟨last,j,px_,pz_,pc_⟩ := advance_coords (w := w) ((all 110 (by decide)).trans cursor.xp) ((all 111 (by decide)).trans cursor.zp)
    ((all 112 (by decide)).trans cursor.cp) ((all 241 (by decide)).trans consts.one) ((all 242 (by decide)).trans consts.two)
    (by omega) (by omega) cr.le room
  exact ⟨_,_,Sequence.transport placed (read.seq (sum_.seq (check.seq last))),by omega,all.union_trans j,
    ⟨px_,pz_,pc_,((h.union_trans j) 113 (by decide)).trans num,((h.union_trans j) 114 (by decide)).trans den,
      (j 127 (by decide)).trans code⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Label
