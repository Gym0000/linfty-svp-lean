import LinftySVP.Layered.Impl.ReduceBasis.TopRounds
import LinftySVP.Layered.Impl.ReduceBasis.TopSuffix

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open SlideMemory (reg field basis)

theorem packetEnd (w : Window) (n : ℕ) : w.ptr+2+2*(n*n)=frameBase w n := by
  unfold frameBase BasisPacket.length
  ring

theorem privateStart (fp n : ℕ) : fp+96 ≤ workBase fp n := by rw [rootWords]; omega

theorem entryBuffer {w : Window} {n} :
    SlideMemory.Buffer (frameBase w n) (workBase (frameBase w n) n) (w.ptr+2) (2*(n*n)) :=
  ⟨⟨by have := w.above; omega,Or.inl (packetEnd w n).le⟩,
    (packetEnd w n).le.trans (by have := privateStart (frameBase w n) n; omega)⟩

private theorem finalFrame {a : Input} {w : Window} (sz : sized w a 2 (wordsB a.B)) :
    suffixArea (frameBase w a.n) (workBase (frameBase w a.n) a.n) a.n (w.ptr+2)⊆footprint w := by
  have space := sz.1
  rw [BasisPacket.payload_length] at space
  let fp := frameBase w a.n
  let p := workBase fp a.n
  have cap : fp+page a.n a.S ≤ w.hi := by dsimp [fp,frameBase]; omega
  have num := (numericRoom fp a.n a.S).trans cap
  have base : fp+96 ≤ p := privateStart fp a.n
  have begins : p ≤ SizePass.limit p a.n a.n := by
    dsimp [SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,
      Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have szEnd := packetEnd w a.n
  have high : w.ptr ≤ fp := by dsimp [fp,frameBase]; omega
  have full : SizePass.limit p a.n a.n ≤ LLL.limit p a.n a.n := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase; omega
  change LLL.limit p a.n a.n ≤ w.hi at num
  change w.ptr+2+2*(a.n*a.n)=fp at szEnd
  change suffixArea fp p a.n (w.ptr+2)⊆footprint w
  intro i h
  simp only [suffixArea,SlideDescriptors.bank,footprint,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico,Finset.mem_range] at *
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
