import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterPayment
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameCopyPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem paidCopyPlane {m d} (A : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257<fp) (hs : 257<src) (hd : 257<dst)
    (apart : src+2*(m*d) ≤ fp+48 ∨ fp+48<src) (si : ss≠48) (di : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d) ≤ dst) :
    PaidRule (SlideMatrices.copyMat ms ds ss ts) (copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A] [basis dst A]
      (SlideFrameCopy.copyFee (2*(m*d))) := by
  let n := 2*(m*d)
  let E := copyWrites fp dst n
  have f : PaidRule SlideCopy.code E [reg 161 n,reg 164 src,reg 166 dst,basis src A]
      [basis dst A] (SlideCopy.stepFee n) := by
    apply SlideInstall.keepPaid (SlideCopy.paid (SlideWire.word A) src dst)
    · intro i h; simp [E,copyWrites,fieldWrites,SlideDescriptors.bank,SlideCopy.area,SlideCopy.ctr,SlideCount.scratch,
        Port.reg,show ctl=256 from rfl] at *; omega
    · intro u h; simp only [known_cons,known_nil,and_true,reg,scalar_holds,basis_holds] at h
      exact ⟨h.1,h.2.1,h.2.2.1,hs,hd,sep,h.2.2.2⟩
    · intro u v _ _ data; exact ⟨data,trivial⟩
  have cost : SlideFrameCopy.copyFee n=11+(3+(3+(3+(SlideCopy.stepFee n+0)))) := by
    simp [SlideFrameCopy.copyFee,SlideCopy.stepFee]; omega
  rw [show 2*(m*d)=n from rfl,cost]
  apply startPaid
  apply advancePaid (SlideStraightCost.paid (twoWords fp 48 ms ds m d hf) (show SlideStraightCost.price (SlideWorkspace.twoWords 48 ms ds)=some 11 from rfl))
  · slide_reads
  · exact Finset.subset_union_left
  slide_step advancePaid (SlideStraightCost.paid (loadField fp 48 n 161 hf) (show SlideStraightCost.price (SlideWorkspace.get 48 161)=some 3 from rfl))
  slide_step advancePaid (SlideStraightCost.paid (loadField fp ss src 164 hf) (show SlideStraightCost.price (SlideWorkspace.get ss 164)=some 3 from rfl))
  slide_step advancePaid (SlideStraightCost.paid (loadField fp ts dst 166 hf) (show SlideStraightCost.price (SlideWorkspace.get ts 166)=some 3 from rfl))
  apply advancePaid f
  · slide_reads
  · exact fun _ h => h
  exact finishPaid (by slide_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
