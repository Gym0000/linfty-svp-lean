import LinftySVP.Layered.Impl.ReduceBasis.TopFillAccum
import LinftySVP.Layered.Impl.ReduceBasis.SlidePaidMatrixMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlidePaidCoeffMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing
open SlideMemory
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

theorem fillMatrixReadP (w : Window) {m d} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (last : p+2*(m*d) ≤ w.hi) (i : Fin m) (j : Fin d)
    (wide : bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width) :
    PRule w (MV.basisCell 63 58 61) (MV.pairWrites 63)
      [reg 164 p,reg 162 (2*d),reg 58 i.val,reg 61 j.val,reg 45 1,basis p B]
      [scalar 63 (B i j).num,scalar 64 (B i j).den] 7 := by
  let a := p+i.val*(2*d)+2*j.val
  let os : Ops := [.mul addr 58 stride,.add aux 61 61,.add addr MV.basis addr,.add aux addr aux] ++ MV.qread 63 aux
  have ij := Gram.index_lt i j
  have im := i.isLt; have jd := j.isLt
  have md : d ≤ m*d := Nat.le_mul_of_pos_left _ (by omega)
  have ar : a+1<w.hi := by dsimp [a]; nlinarith
  have big : 257<a := by dsimp [a]; omega
  have ne (r : ℕ) (h : r ≤ 64) : a≠r := by omega
  have ne' (r : ℕ) (h : r ≤ 64) : a+1≠r := by omega
  have addrInt : (p : ℤ)+i.val*(2*(d : ℤ))+(j.val+j.val)=(a : ℤ) := by dsimp [a]; ring
  have adr : (((p : ℤ)+i.val*(2*(d : ℤ)))+(j.val+j.val)).toNat=a := by rw [addrInt]; simp
  have lastAddr : ((((p : ℤ)+i.val*(2*(d : ℤ)))+(j.val+j.val))+1).toNat=a+1 := by rw [addrInt]; omega
  apply fillBlockP os _ (PhysicalRule.uniform (matrixRead B p hp i j))
  intro u h
  have q := SlideWire.toPairs B p u h.2.2.2.2.2.1 i j
  rw [show p+2*(i.val*d+j.val)=a by dsimp [a]; ring] at q
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨bp,st,ix,jy,oneU,_⟩ := h
  simp (disch := decide) [os,MV.qread,addr,aux,stride,MV.basis,one,safeBlock,safeOp,Op.instruction,
    Op.eval,Named.Op.lower,bank,memoryAddresses,operands,Finsupp.update_apply,bp,st,ix,jy,oneU,
    adr,lastAddr,ne,ne',q.num,q.den]
  (repeat' apply And.intro) <;> first
    | exact wide.1 | exact wide.2 | window_close
    | (exact bitsBelow (by nlinarith))

theorem fillMatrixDigitsP (w : Window) (q : ℚ) (c : ℤ) (W : ℕ) (high : 256<w.hi)
    (nonneg : 0 ≤ c) (cap : c+MV.cellBill q ≤ (W : ℤ)) (wide : W.size ≤ (w.env 0).width) :
    PRule w (Layered.block matrixAdd) {65,152}
      [reg 65 q.num.natAbs.size,reg 66 q.den.size,scalar 152 c,reg 67 3]
      [scalar 152 (c+cellBill q)] 4 := by
  apply fillBlockP matrixAdd _ (PhysicalRule.uniform (matrixDigits q c))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  have bill : cellBill q=3+2*((q.num.natAbs.size : ℤ)+q.den.size) := by
    simp [cellBill,Encoding.encRat_length]; ring
  rw [bill] at cap
  simp [matrixAdd,safeBlock,safeOp,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
    Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
  (repeat' apply And.intro) <;> first
    | exact Kern.bits_le (by omega) (by omega) wide
    | exact Kern.ab_le (by omega) wide | window_close

theorem fillVectorReadP (w : Window) {d} (z : Coeff d) (p : ℕ) (hp : 257<p) (last : p+d ≤ w.hi)
    (j : Fin d) (wide : bits (z j) ≤ (w.env 0).width) :
    PRule w (MV.getZ 63 170 61) {48,63} [reg 170 p,reg 61 j.val,SlideMemory.coeff p z] [scalar 63 (z j)] 4 := by
  intro u h
  have val := h.2.2.1 j
  change u (p+j.val)=z j at val
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  have loc : ((p : ℤ)+j.val).toNat=p+j.val := by omega
  have ne : p+j.val≠48 := by omega
  have st := Steps.block (w := w) (m := u) [.add 48 170 61,.load 63 48] (by
    simp [safeBlock,safeOp,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
      Finsupp.update_apply,h.1,h.2.1,loc,ne,val]
    (repeat' apply And.intro) <;> first | exact wide | window_close)
  refine ⟨_,3,Steps.ifTrue (by change 0 < u 170; rw [h.1]; omega) (by exact show 256<w.hi by omega)
    (by change bits (u 170) ≤ _; rw [h.1]; exact bitsBelow (by omega)) st,by omega,?_,?_,trivial⟩
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [scalar_holds,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,loc,ne,val]

theorem fillVectorDigitP (w : Window) (z c : ℤ) (W : ℕ) (high : 256<w.hi)
    (nonneg : 0 ≤ c) (cap : c+(z.natAbs.size : ℤ)+1 ≤ (W : ℤ)) (wide : W.size ≤ (w.env 0).width) :
    PRule w (Layered.block vectorAdd) {139} [reg 65 z.natAbs.size,scalar 139 c,reg 45 1]
      [scalar 139 (c+(z.natAbs.size : ℕ)+1)] 2 := by
  apply fillBlockP vectorAdd _ (PhysicalRule.uniform (vectorDigit z c))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  simp [vectorAdd,inc,one,safeBlock,safeOp,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
    Finsupp.update_apply,h.1,h.2.1,h.2.2]
  (repeat' apply And.intro) <;> first | exact Kern.bits_le (by omega) (by omega) wide | exact Kern.ab_le (by omega) wide | window_close

theorem fillShapeP (w : Window) (m d W : ℕ) (high : 256<w.hi) (cap : LLL.shape m d ≤ W)
    (wide : W.size ≤ (w.env 0).width) :
    PRule w (Layered.block shapeOps) {152,67}
      [reg 65 m.size,reg 66 d.size,reg 160 m,reg 161 d] [scalar 152 (LLL.shape m d : ℤ),reg 67 3] 6 := by
  apply fillBlockP shapeOps _ (PhysicalRule.uniform (shapeMeter m d))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  have c := cap
  unfold LLL.shape at c
  simp [shapeOps,safeBlock,safeOp,Op.instruction,Op.eval,Named.Op.lower,bank,memoryAddresses,operands,
    Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
  (repeat' apply And.intro) <;> first | exact Kern.bits_le (by omega) (by omega) wide | exact Kern.ab_le (by omega) wide | window_close

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
