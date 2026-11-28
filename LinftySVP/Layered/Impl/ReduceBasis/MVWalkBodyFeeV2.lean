import LinftySVP.Layered.Impl.ReduceBasis.MVWalkLoopFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkBody

/-! A complete walk call with positive fuel, including the saved target and
width and their restoration, within its frozen work and a reserve that grows
with the bit length of the scale and with the rank. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel

theorem body_count {m d B t V p s tp vp zp xp a} (input : @Face.Input m d B t V p s tp vp a)
    (layout : Arrangement B V p s tp vp zp xp) (n k : ℕ) (z : Coeff d) (cp : a current.val=(zp : ℤ))
    (rp : a residual.val=(xp : ℤ)) (scaleEntry : a scale.val=(n : ℤ)) (fuelEntry : a fuel.val=((k+1 : ℕ) : ℤ))
    (vec : CoeffAt a zp z) (ops pk : ℕ) (cash : Ledger a ops pk) :
    Executed.count body a+(44+16*n.size+32*d) ≤ (C5.walk B V t n (k+1) z).work := by
  let os : Ops := [mov originalT target,mov savedWidth wt,mov remaining fuel]
  let b := evalBlock os a
  have st := Physical.blockRun os a (by simp [os,mov,Named.Op.lower])
  have ab : SameOutside savedRegs a b := evalBlock_frame (by
    simp [os,mov,originalT,savedWidth,remaining,savedRegs,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have raw : Face.Raw B t V p s tp vp a := ⟨input.matrix,input.point,input.pointPtr,input.listPtr,input.listLen,input.above,input.vecs⟩
  have b0 := raw.keep ab (by decide) (by decide)
  have ptr : a 165=(tp : ℤ) := input.pointPtr
  have width : a 153=(pwidth t : ℤ) := input.pointWidth
  have fuel : a 175=((k+1 : ℕ) : ℤ) := fuelEntry
  have fr : Frame B t V p s tp vp zp xp n b := by
    refine ⟨layout,b0.matrix,b0.point,b0.vecs,b0.above,?_,?_,b0.listPtr,b0.listLen,(ab _ (by decide)).trans cp,
      (ab _ (by decide)).trans rp,(ab _ (by decide)).trans input.basisWidth,(ab _ (by decide)).trans scaleEntry,
      local_literals (ab.mono (by decide : savedRegs⊆locals 181)) input.literals⟩ <;>
      simp [b,os,originalT,target,savedWidth,wt,remaining,Walk.fuel,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
        Finsupp.update_apply,input.literals.1,ptr,width]
  have rem : b remaining.val=((k+1 : ℕ) : ℤ) := by
    simp [b,os,originalT,savedWidth,remaining,Walk.fuel,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      input.literals.1,fuel]
  have bvec := vec.bank ab (by decide)
  have bCash := cash.keep ab (by decide) (by decide)
  obtain ⟨c,run,_,_,_⟩ := loop_path fr k z bvec ops pk rem bCash
  have lc := loop_count fr k z bvec ops pk rem bCash
  have on : 0 < b remaining.val := by rw [rem]; positivity
  have loopRun := Physical.yes (r := remaining) (b := op (inc ledger)) on run
  let restore : Ops := [mov target originalT,mov wt savedWidth]
  have back := Physical.blockRun restore c (by simp [restore,mov,Named.Op.lower])
  change Executed.count (.seq (block os) (.seq (.ifPos remaining (.whilePos remaining iteration) (op (inc ledger)))
    (.seq (block restore) .skip))) a+_ ≤ _
  rw [Executed.seq st (loopRun.seq (back.seq (Physical.skip _))),Executed.seq loopRun (back.seq (Physical.skip _)),
    Executed.seq back (Physical.skip _),Executed.skip,Executed.block os a (by simp [os,mov,Named.Op.lower]),
    Executed.block restore c (by simp [restore,mov,Named.Op.lower]),Executed.yes on run]
  change 3+(1+Executed.count (.whilePos remaining iteration) b+(2+0))+_ ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
