import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueOperands
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueWindow
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageHead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps Mapped

theorem glueFramed {w t E P Q} (f : Fragment t E P Q) (path : ∀ u, P u → ∃ v k, Steps w t u v k) :
    ∀ u, P u → ∃ v k, Steps w t u v k ∧ SameOutside E u v ∧ Q v := by
  obtain ⟨b,ref⟩ := f
  intro u pre
  obtain ⟨v,k,actual⟩ := path u pre
  obtain ⟨v',_,old,_,fr,out⟩ := ref b.window b.fits_window u pre
  obtain rfl : v=v' := uniqueMemory actual old
  exact ⟨v,k,actual,fr,out⟩

theorem glueJoin (w : Window) (old pk x y : ℕ) (hi : 256<w.hi)
    (a : addressBits old ≤ (w.env 0).width) (b : addressBits pk ≤ (w.env 0).width)
    (c : addressBits x ≤ (w.env 0).width) (d : addressBits y ≤ (w.env 0).width) :
    ∀ u, UniformMappedJoin.Input old pk x y u →
      ∃ v k, Steps w joinCost u v k ∧ SameOutside joinWrites u v ∧ Ledger v (old+x) (max pk y) := by
  apply glueFramed (UniformMappedJoin.fragment ..)
  rintro u ⟨oldAt,peakAt,⟨xAt,yAt⟩,zero⟩
  change u 216=(x:ℤ) at xAt
  change u 217=(y:ℤ) at yAt
  let os : Ops := [.add 216 216 253,.sub 154 254 217]
  let v := evalBlock os u
  have go := Steps.block (w := w) (m := u) os (by
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,oldAt,peakAt,xAt,yAt]
    omega)
  have key : v 154=(pk:ℤ)-y := by simp [v,os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,peakAt,yAt]
  have g : bits (v 154) ≤ (w.env 0).width := key ▸ (Top.fillNatDiffBits (Kern.bits_nat b) (Kern.bits_nat d))
  by_cases on : 0<v 154
  · have st := Steps.atom (w := w) (m := v) (.add 217 254 44) (by simp [Named.Op.lower]) (by
      simp [safeOp,v,os,evalBlock,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
        Op.eval,Finsupp.update_apply,peakAt,zero]
      window_close)
    exact ⟨_,_,go.seq (Steps.ifTrue (r := (154:R)) on hi g st)⟩
  · exact ⟨_,_,go.seq (Steps.ifFalse (r := (154:R)) on hi g (Steps.skip w v))⟩

theorem glueChange {m d} (w : Window) (B : Mat m d) (s : Run (Change d)) (fp up dir n : ℕ)
    (hu : 257<up) (hf : 257<fp) (endAt : fp+2<w.hi) (dim : d<w.hi) (upHi : up<w.hi)
    (bW : addressBits (width B) ≤ (w.env 0).width)
    (cW : addressBits (width (applyChange B s.out)) ≤ (w.env 0).width) :
    ∀ u, UniformMappedMeters.ChangeInput B s fp up dir n u →
      ∃ v k, Steps w (block changeOps) u v k ∧ SameOutside changeWrites u v ∧
        BasisAt (SlideWire.changeGrid s.out) up (2*d) v ∧ v 252=((width B+width (applyChange B s.out):ℕ):ℤ) := by
  apply glueFramed (UniformMappedMeters.changeFragment B s fp up dir n hf hu)
  rintro u ⟨h,rank,encoded,zero⟩
  have far (r : ℕ) (hr : r≤255) : (fp+1=r)=False := eq_false (by omega)
  refine ⟨_,_,Steps.block _ ?_⟩
  simp (disch := decide) [changeOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
    Op.eval,Finsupp.update_apply,h.origin,h.widthB,h.changePtr,rank,encoded,zero,(by omega),far]
  change addressBits (width (B*FasterSVP.GDD26.intMatrixRat s.out)) ≤ _ at cW
  window_close

theorem glueDestination (w : Window) (fp sp d : ℕ) (high : 257<fp)
    (endAt : preparedBase fp d < w.hi) (ptr : sp<w.hi) :
    ∀ u, u 255=(fp:ℤ) ∧ u 146=(sp:ℤ) ∧ u 161=(d:ℤ) →
      ∃ v k, Steps w destCode u v k ∧ SameOutside destWrites u v ∧ v 166=(dest fp sp d:ℤ) := by
  apply glueFramed (UniformMappedTransport.destinationFragment fp sp d)
  rintro u ⟨origin,source,rank⟩
  change fp+2+3*d < w.hi at endAt
  let a := evalBlock destOps u
  have go := Steps.block (w := w) (m := u) destOps (by
    simp [destOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,origin,source,rank]
    (repeat' apply And.intro) <;> first
      | exact Kern.bits_le (T := w.hi) (by omega) (by omega) (Kern.window_bits w)
      | window_close)
  have tag : a 151=((fp+2+d:ℕ):ℤ)-sp := by
    simp [a,destOps,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,origin,source,rank]
  have testW : bits (a 151) ≤ (w.env 0).width := tag ▸ Top.fillNatDiffBits (Top.bitsBelow (by omega)) (Top.bitsBelow ptr)
  by_cases on : 0<a 151
  · have st := Steps.block (w := w) (m := a) moveDest (by
      simp [a,moveDest,destOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
        Op.eval,evalBlock,Finsupp.update_apply,origin,source,rank]
      (repeat' apply And.intro) <;> first
        | exact Kern.bits_le (T := w.hi) (by omega) (by omega) (Kern.window_bits w)
        | window_close)
    exact ⟨_,_,go.seq (Steps.ifTrue (r := (151:R)) on (by change 256<w.hi; omega) testW st)⟩
  · exact ⟨_,_,go.seq (Steps.ifFalse (r := (151:R)) on (by change 256<w.hi; omega) testW (Steps.skip w a))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
