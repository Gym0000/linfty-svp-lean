import LinftySVP.Layered.Impl.ReduceBasis.KernEmbed
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support
import LinftySVP.Layered.Impl.ReduceBasis.SlideChangeKernelFee
import LinftySVP.Layered.Impl.ReduceBasis.TopFillLoop

/-! The install embed reads a column-major change and paints a row-major
right factor for the following matrix product. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (reg basis change)
open FasterSVP.GDD26 (intMatrixRat)

/-- The row-major address and both actual stores of an embedded integer. -/
theorem writeRowP (w : Window) {d : ℕ} (dst : ℕ) (i j : Fin d) (z : ℤ)
    (hd : 257 < dst) (room : dst+2*(d*d) < w.hi) (wide : bits z ≤ (w.env 0).width) :
    Top.PFrag w (SlideMatrices.writeInteger false) (SlidePlane.writes (SlideEmbed.address dst false i j))
      (fun u => u 161=(d : ℤ) ∧ u 166=(dst : ℤ) ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ) ∧ u 142=z)
      (fun v => Rational.Pair v (SlideEmbed.address dst false i j) (z : ℚ)) 8 := by
  let wd := SlideEmbed.address dst false i j
  have ij : i.val*d+j.val < d*d := by
    have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    have := j.isLt
    omega
  have a : ((dst : ℤ)+(((i.val : ℤ)*d+j.val)+((i.val : ℤ)*d+j.val))).toNat=wd := by
    dsimp [wd,SlideEmbed.address,SlideTransfer.linear]; omega
  have b : ((dst : ℤ)+(((i.val : ℤ)*d+j.val)+((i.val : ℤ)*d+j.val))+1).toNat=wd+1 := by
    dsimp [wd,SlideEmbed.address,SlideTransfer.linear]; omega
  have ne (k : ℕ) (low : k≤149) : k≠wd := by omega
  have dsq := Nat.le_mul_self d
  apply Top.fillBlockP _ _ (SlideMemory.PhysicalRule.uniform (SlideEmbed.writePath dst false i j z hd))
  intro u h
  simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
    Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,a,b,ne]
  (repeat' apply And.intro) <;> first | omega | exact Top.abBelow (by omega)

theorem embedRegsP (w : Window) {n d : ℕ} (start : ℕ) (V : Change n) (src dst : ℕ)
    (hs : 257 < src) (hd : 257 < dst) (sep : src+2*(n*n) ≤ dst ∨ dst+2*(d*d) ≤ src)
    (srcEnd : src+2*(n*n) < w.hi) (dstEnd : dst+2*(d*d) < w.hi)
    (sn : start < w.hi) (nn : n < w.hi) (dn : d < w.hi)
    (wV : ∀ i j, bits (V i j) ≤ (w.env 0).width)
    (wE : ∀ i j, bits (embed (d := d) start V i j) ≤ (w.env 0).width) :
    Top.PRule w SlideMatrices.embedCode (SlideFrameCopy.external dst (2*(d*d)))
      [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,reg 167 start,reg 168 n,change src V]
      [basis dst (intMatrixRat (embed (d := d) start V))] (SlideEmbed.tableFee d) := by
  let E := embed (d := d) start V
  let l := SlideTransfer.rowMap dst d d hd
  let P := SlideEmbed.Input d start V src dst
  have cells (i j : Fin d) : Top.PFrag w (.seq SlideMatrices.select (SlideMatrices.writeInteger false))
      (SlidePlane.writes (l.word i j)) (fun u => P u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ))
      (fun v => Rational.Pair v (l.word i j) (E i j : ℚ)) 35 := by
    let post (u : Memory) := u 161=(d : ℤ) ∧ u 166=(dst : ℤ) ∧
      u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ) ∧ u 142=E i j
    have read : Top.PFrag w SlideMatrices.select (SlidePlane.writes (l.word i j))
        (SlideEmbed.state start V src dst i j) post 27 := by
      apply Kern.retainP (Kern.selectP w start V src dst i j srcEnd nn sn dn.le (by omega) wV)
        (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      intro u v h fr val
      exact ⟨(fr _ (by decide)).trans h.1.rank,(fr _ (by decide)).trans h.1.output,
        (fr _ (by decide)).trans h.2.1,(fr _ (by decide)).trans h.2.2,val⟩
    exact read.seq (writeRowP w dst i j (E i j) hd dstEnd (wE i j))
  have paint := Kern.paintP w l (intMatrixRat E) P _ 35 (fun fr h => h.keep fr)
    (fun _ h => ⟨h.rows,h.rank⟩) (by omega) dn dn cells
  apply Kern2.paidP (SlideMemory.paidEmbedRegs d start V src dst hs hd sep)
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨row,col,sp,dp,origin,len,words⟩ := h
  obtain ⟨v,k,st,_,_,_⟩ := paint u ⟨row,col,sp,dp,origin,len,hs,hd,sep,fun i j =>
    (SlideWire.toPairs _ _ u words j i).num.trans (Rat.num_intCast _)⟩
  exact ⟨v,k,st⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
