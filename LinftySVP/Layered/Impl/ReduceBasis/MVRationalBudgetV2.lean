import LinftySVP.Layered.Impl.ReduceBasis.MVWidthCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

/-- One uniform budget for both canonical rational operands and the actual
Euclidean normalization. All completions of these two pairs are allowed. -/
theorem qbin_uniform (k : Rational.Kind) (dst a b : R) (x y : ℚ) (W : ℕ)
    (hx : Rational.Width x W) (hy : Rational.Width y W)
    (ad : (a+1).val=a.val+1) (bd : (b+1).val=b.val+1) (dd : (dst+1).val=dst.val+1)
    (ah : 49<a.val) (bh : 49<b.val) (dh : 49<dst.val) :
    let D := insert dst.val (insert (dst.val+1) (locals 44))
    Paid (qbin k dst a b) D (fun m => Literals m ∧ Rational.Pair m a.val x ∧ Rational.Pair m b.val y)
      (fun u => Rational.Pair u dst.val (k.value x y)) (74+60*W) := by
  intro D
  let budget : Budget := ⟨74+60*W,257,2*W+1⟩
  refine ⟨budget,?_⟩
  intro w fit m pre
  obtain ⟨lit,ha,hb⟩ := pre
  have room : 256<w.hi := fit.1
  have zeroWidth : bits (0 : ℤ)=0 := rfl
  have wide : 2*W+1 ≤ (w.env 0).width := fit.2
  let prep := qmov 10 a ++ qmov 12 b
  let s := evalBlock prep m
  have f : SameOutside (locals 44) m s := evalBlock_frame (by
    simp [prep,qmov,mov,writesIn,Named.Op.lower,bank,Op.writeAddress,locals])
  have a9 : a.val ≠ 9 := by omega
  have b9 : b.val ≠ 9 := by omega
  have b10 : b.val ≠ 10 := by omega
  have b11 : b.val ≠ 11 := by omega
  have d11 : 11 ≠ dst.val := by omega
  have d44 : 44 ≠ dst.val := by omega
  have xx : Rational.Pair s 10 x := by
    constructor <;> simp (disch := omega) [s,prep,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ad,bd,lit.1,ha.num,ha.den,a9]
  have yy : Rational.Pair s 12 y := by
    constructor <;> simp (disch := omega) [s,prep,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,ad,bd,lit.1,hb.num,hb.den,b9,b10,b11]
  have initSafe : safeBlock w prep m := by
    have wa := a.isLt; have wb := b.isLt; have wa' := (a+1).isLt; have wb' := (b+1).isLt
    have nx := hx.num; have denx := hx.den; have ny := hy.num; have deny := hy.den
    have dx : addressBits x.den ≤ W := hx.den
    have dy : addressBits y.den ≤ W := hy.den
    simp (disch := omega) [prep,qmov,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,ad,bd,lit.1,ha.num,ha.den,hb.num,hb.den,a9,b9,b10,b11,zeroWidth] <;> omega
  obtain ⟨u,j,mid,cost,steady,out,sized⟩ := Rational.run k x y W xx yy hx hy room wide
  have zeroS : s 44=0 := (f _ (by decide)).trans lit.1
  have zeroU : u 44=0 := (steady _ (by decide)).trans zeroS
  let os := qmov dst 10
  have lastSafe : safeBlock w os u := by
    have nd := dst.isLt; have nd' := (dst+1).isLt
    have nx := sized.num; have dx := sized.den
    have adx : addressBits (k.value x y).den ≤ 2*W+1 := sized.den
    simp (disch := omega) [os,qmov,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,dd,zeroU,out.num,out.den,d11,d44,zeroWidth] <;> omega
  let final := evalBlock os u
  have path : Steps w (qbin k dst a b) m final (4+(j+(2+0))) :=
    (Steps.block prep initSafe).seq (mid.seq ((Steps.block os lastSafe).seq (Steps.skip w _)))
  obtain ⟨v,physical,frame,answer⟩ := qbin_path k dst a b m x y lit ha hb ad bd dd ah bh dh
  obtain rfl : final=v := physical.memory path
  exact ⟨final,_,path,by omega,frame,answer⟩

theorem qbin_count (k : Rational.Kind) (dst a b : R) (m : Memory) (x y : ℚ) (W : ℕ)
    (hx : Rational.Width x W) (hy : Rational.Width y W) (lit : Literals m)
    (sx : Rational.Pair m a.val x) (sy : Rational.Pair m b.val y)
    (ad : (a+1).val=a.val+1) (bd : (b+1).val=b.val+1) (dd : (dst+1).val=dst.val+1)
    (ah : 49<a.val) (bh : 49<b.val) (dh : 49<dst.val) : Executed.count (qbin k dst a b) m ≤ 74+60*W :=
  Executed.paid (qbin_uniform k dst a b x y W hx hy ad bd dd ah bh dh) ⟨lit,sx,sy⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
