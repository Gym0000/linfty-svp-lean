import LinftySVP.Layered.Impl.ReduceBasis.MVBasicProviderV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit C5 MV ArrayKernel

/-- Explicit high endpoint of the dense layout, including the LLL copy and
cache, both candidate destinations, the rank planes and both sort buffers. -/
theorem basic_heap_bound (p m d : ℕ) :
    (Mapped.basicArea p m d).hi ≤ p+64*2^d*(m+d+2)^2 := by
  have small : 2^(d-1) ≤ (2 : ℕ)^d := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have left := Nat.mul_le_mul small (show d-1 ≤ d from Nat.sub_le ..)
  have right := Nat.mul_le_mul_right d small
  have pos := Nat.one_le_pow d 2 (by decide)
  generalize eq : (2 : ℕ)^d=N at small left right pos ⊢
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  simp only [Mapped.basicArea,Rank.limit,Mapped.preparedBase,Mapped.answerBase,Mapped.frame,BasicPreparation.scratch,
    LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
    Layer.top,Layer.scratch,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG,Filter.footprint,eq,
    max_le_iff]
  simp only [Nat.succ_eq_add_one] at *
  constructor
  · constructor
    · ring_nf; omega
    · ring_nf at right left ⊢; omega
  · ring_nf; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
