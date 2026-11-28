import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

/-- Physical matrix and frame locations of a canonical install. These bounds
also apply to the rectangular suffix at a public column round. -/
theorem lllEnd {m d n} (p : ℕ) (hm : m≤n) (hd : d≤n) : LLL.limit p m d ≤ p+30*(n+2)^2 := by
  simp only [LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,
    SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
  nlinarith

theorem blockEnd {m d k n} (p : ℕ) (hm : m≤n) (hd : d≤n) (hk : k≤n) :
    SlideBlock.limit p m d k ≤ p+30*(n+2)^2 := by
  simp only [SlideBlock.limit,SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
  nlinarith

theorem ceiling_le {m d n} (p : ℕ) (hm : m≤n) (hd : d≤n) :
    ceiling p m d ≤ p+30*(n+2)^2 := by
  have ht : d-1≤n := (Nat.sub_le ..).trans hd
  exact max_le (lllEnd p hm hd) (max_le (lllEnd p hm ht) (max_le (lllEnd p hd hd) (blockEnd p hm hd ht)))

theorem buffers_le {m d n} (p : ℕ) (hm : m≤n) (hd : d≤n) :
    bufferStart p m d ≤ p+12*(n+2)^2 := by
  have ht : d-1≤n := (Nat.sub_le ..).trans hd
  have hmd := Nat.mul_le_mul hm hd
  have hmt := Nat.mul_le_mul hm ht
  have hdd := Nat.mul_le_mul hd hd
  have htt := Nat.mul_le_mul ht ht
  unfold bufferStart
  nlinarith

theorem canonical_end {m d n} (a : SlidePort.Args m d) (fp : ℕ) (hm : m≤n) (hd : d≤n) :
    top a fp ≤ fp+96+54*(n+2)^2 := by
  let base := SlidePort.scratchBase fp a .install
  have den : base ≤ fp+96+12*(n+2)^2 := by
    have hmd := Nat.mul_le_mul hm hd
    have hdd := Nat.mul_le_mul hd hd
    simp only [base,SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,
      SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlidePort.Entry.slots,
      SlideCalls.frameWords,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    rcases le_total (2*(d*d)) d with small | large
    · rw [max_eq_right small]; nlinarith
    · rw [max_eq_left large]; nlinarith
  have b := buffers_le base hm hd
  have c := ceiling_le (bufferStart base m d) hm hd
  change ceiling (bufferStart base m d) m d ≤ _
  omega

theorem page_room (n S : ℕ) : 96+54*(n+2)^2 ≤ page n S := by
  let x := n+S+2
  have large : 2≤x := by dsimp [x]; omega
  have sq := Nat.pow_le_pow_left (show n+2≤x by dsimp [x]; omega) 2
  have four := Nat.pow_le_pow_left large 2
  have many := Nat.pow_le_pow_left large 7
  have scaled := Nat.mul_le_mul_right (x^2) many
  have eq : x^7*x^2 = x^9 := by ring
  have pow := Nat.pow_le_pow_right (show 0<x by omega) (by decide : 9≤2048)
  have enough : 96+54*(n+2)^2 ≤ x^2048 := by norm_num at four many scaled; omega
  exact (enough.trans (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^n))

theorem top_in_page {m d n} (a : SlidePort.Args m d) (fp S : ℕ) (hm : m≤n) (hd : d≤n) :
    top a fp ≤ fp+page n S := by
  have endAt := canonical_end a fp hm hd
  have room := page_room n S
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
